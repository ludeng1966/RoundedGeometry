"""Cross-check Lean numbering with a direct list of canonical set partitions."""
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def write(path,data):
    path.write_text(data,encoding="utf8",newline="\n")


def read(name):
    return (ROOT/name).read_text(encoding="utf8").strip()


def lean(name,*args,reject=None):
    cmd=["lake","env","lean","--run",name,*args]
    proc=subprocess.run(cmd,cwd=ROOT,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    result=proc.stdout.decode("utf8").replace("\r\n","\n").strip()
    if reject is None:
        assert proc.returncode==0 and "warning:" not in result, (name,args,result[:500])
    else:
        assert proc.returncode!=0 and reject in result, (name,args,reject,result[:500])
    return result


def strings(n, prefix=()):
    if len(prefix)==n:
        yield prefix
        return
    for k in range(max(prefix,default=-1)+2):
        yield from strings(n,prefix+(k,))


def bell(n):
    count=[1]
    for i in range(n):
        count.append(sum(comb(i,j)*count[j] for j in range(i+1)))
    return count[-1]


def numbering(out):
    raw=lean("tests/CodecCheck.lean")
    write(out/"ranks.tsv",raw+"\n")
    rows=iter(raw.splitlines())
    stats=[]
    for n in range(1,7):
        cnt=bell(n)
        k=(cnt-1).bit_length()
        partitions=list(strings(n))
        assert len(partitions)==cnt
        for t,w in enumerate(partitions):
            heads=[w.index(x) for x in w]
            text=lambda xs:",".join(map(str,xs))
            assert next(rows).split("\t")==list(map(str,[n,t,text(w),text(heads),k,k+n,2**n]))
        stats.append(dict(n=n,Bell=cnt,off_bits=k,full_bits=n+k,full_cases=cnt*2**n))
    assert next(rows,None) is None
    return stats


def client(*args,reject=None):
    return lean("Codec.lean",*args,reject=reject)


def run(out):
    assert __debug__, "Use without -O"
    out.mkdir(parents=True,exist_ok=True)
    stats=numbering(out)
    demo=client("demo")
    write(out/"demo.txt",demo+"\n")
    assert demo==client("encode","examples/reports.csv")
    sample=read("examples/reports.csv")
    assert demo==("\n".join(["n=5  Bell=52  off_bits=6  full_bits=11","reports",sample,
         "heights",read("examples/heights.csv"),"labels=[0, 1, 2, 2, 1]",
         "off=44  bits=101100","full=1432  bits=10110011000",
         "local_off=13  messages=20  bits=01101","local_full=131  messages=180  bits=10000011","PASS round trip"]))
    assert client("decode","examples/heights.csv","1432")==sample
    without="\n".join(",".join("_" if i==j else val for j,val in enumerate(row.split(",")))
                      for i,row in enumerate(sample.splitlines()))
    assert client("off","examples/heights.csv","44")==without
    assert client("local","examples/heights.csv","131")==sample
    assert client("local-off","examples/heights.csv","13")==without
    tree=client("inspect","examples/heights.csv")
    assert tree.endswith("off_messages=20  full_messages=180  off_bits=5  full_bits=8")
    write(out/"events.txt",tree+"\n")
    nested=client("encode","examples/nested.csv")
    assert "labels=[0, 1, 0]\noff=2  bits=010\nfull=23  bits=010111\n" in nested
    assert "local_off=1  messages=4  bits=01\nlocal_full=2  messages=32  bits=00010\nPASS round trip" in nested
    assert client("local","examples/nested-heights.csv","2")==read("examples/nested.csv")
    assert client("decode","examples/nested-heights.csv","23")==read("examples/nested.csv")
    n=100
    b=bell(n)
    k=(b-1).bit_length()
    assert client("cost","100")==f"n={n}  Bell={b}  off_bits={k}  full_bits={k+n}"
    problems=[("bad_zero","0-\n","Use ."),
              ("division_by_zero","1/0+\n","Denominator"),
              ("non_square","2+,1+\n","square"),
              ("asymmetric","2+,1-\n1+,2+\n","symmetric"),
              ("nontransitive","3+,2+,1+\n2+,3+,2+\n1+,2+,3+\n","Inconsistent")]
    with TemporaryDirectory(dir=out) as tmp:
        file=Path(tmp)/"in.csv"
        for _,raw,explanation in problems:
            write(file,raw)
            client("encode",str(file),reject=explanation)
        write(file,"1,2\n2,2\n")
        client("inspect",str(file),reject="Invalid height")
        client("local-off",str(file),"0",reject="Invalid height")
        write(file,"0\n")
        assert client("local-off",str(file),"0")=="_"
        assert client("local",str(file),"0")=="0+"
        assert client("local",str(file),"1")=="."
        write(file,"\n".join(",".join("3+" if i==j else ("5/2+" if i%4==j%4 else "5/2-")
                          for j in range(16)) for i in range(16))+"\n")
        sixteen=client("encode",str(file))
        assert "off=6453213086  bits=" in sixteen and "full=422917772869631  bits=" in sixteen
        assert "local_off=6453213086  messages=10480142147" in sixteen
        assert "local_full=211458886402048  messages=686826595745792" in sixteen
        assert sixteen.endswith("PASS round trip")
    client("decode","examples/heights.csv","1664",reject="out of range")
    client("off","examples/nested-heights.csv","3",reject="not canonical")
    client("local","examples/heights.csv","180",reject="out of range")
    client("local-off","examples/heights.csv","20",reject="out of range")
    cases=sum(r["full_cases"] for r in stats)
    labels=sum(r["Bell"] for r in stats)
    report=dict(status="PASS",numbering=stats,ordinals=labels,full_tables=cases,
         entry_checks=sum(r["n"]**2*r["full_cases"] for r in stats),
         off_entry_checks=sum(r["n"]*(r["n"]-1)*r["Bell"] for r in stats),
         demo=dict(n=5,off=44,full=1432,local_off=13,local_full=131),
         nested=dict(n=3,off=2,full=23,local_off=1,local_full=2),
         stress=dict(n=16,entries=256,off=6453213086,full=422917772869631),
         large_count=dict(n=n,Bell=b,off_bits=k,full_bits=k+n),
         rejected=[s[0] for s in problems]+["out_of_range","noncanonical","height_inspect",
             "height_decode","local_range","local_off_range"])
    write(out/"codec.json",json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(f"PASS integer codec, {labels} ordinals and {cases} full matrices, demo, nested, stress, {len(report['rejected'])} rejects")


if __name__=="__main__":
    run(Path(sys.argv[1]).resolve())
