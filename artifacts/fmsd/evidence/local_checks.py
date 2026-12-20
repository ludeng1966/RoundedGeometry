"""Reconstruct 104 fixed-center decisions. Add --live for C++17 and Z3."""
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import chain
import os,sys,subprocess,re,csv,json,shutil
from exact import ROOT, read, bands, bits, decode, image, rank, solve, hull, flatten, inside
d=ROOT/'local'
sys.path.insert(0,str(d))
from local_cases import independent, invoke

def text(p):return p.read_text(encoding='utf-8-sig')
def words(p):return re.findall(r'#x([a-f0-9]{8})',text(p))
def check_query(path,R,W):
    assert '(set-logic QF_FP)' in text(path)
    checks=flatten(R)+[k for w in W for span in w for k in span]
    assert words(path)==[bits(k) for k in checks],path

live='--live' in sys.argv
data=ROOT/'data'
totals=Counter()
seen=set()
def decision(file,out):
    assert out in ('sat','unsat') and file not in seen
    seen.add(file)
    if live:
        s=subprocess.check_output([z3,'-T:60',str(file)],text=True,timeout=80)
        assert s.strip()==out,(s,file)
    totals[out]+=1

with TemporaryDirectory() as td:
    work=Path(td)
    if live:
        z3=os.getenv('Z3_BIN') or shutil.which('z3')
        cc=os.getenv('CXX') or shutil.which('clang++') or shutil.which('g++')
        assert z3 and cc, 'Set CXX and Z3_BIN or add both tools to PATH'
        print(subprocess.check_output([z3,'-version'],text=True).strip())
        exe=work/('local.exe' if os.name=='nt' else 'local')
        subprocess.run([cc,'-std=c++17','-O2','-fno-fast-math','-ffp-contract=off',
                        str(d/'local_rank_bnb.cpp'),'-o',str(exe)],check=True)

    old=json.loads(text(d/'local_rank.json'))
    assert len(old)==86
    assert Counter(t['status'] for t in old)==dict(SAFE=63,BAD=22,OUTSIDE=1)
    for t in old:
        stmt=d/t['stmt']
        smt=d/'smt2'/t['smt']
        if live:
            now,_=invoke(stmt,t['centre_arg'],t['eps'],work/t['smt'],0,exe)
            for key in ['status','nodes','splits','box','dim','words','witness']:
                assert t[key]==now[key],(key,stmt)
            assert text(work/t['smt'])==text(smt)
        else:
            # The preserved ledger stores signed witness ranks. The original
            # independent routine also takes a list of their bit encodings.
            t['witness_hex']=[bits(k) for k in t['witness']]
            independent(stmt,t['centre_arg'],F(t['eps']),t)
        _,W,_=read(stmt)
        if t['status']=='OUTSIDE':
            assert '(assert true)' in text(smt) and not words(smt)
        else:
            check_query(smt,t['box'],bands(W))
        assert t['z3']==('unsat' if t['status']=='SAFE' else 'sat')
        decision(smt,t['z3'])
    print('86 records, including one box exit',dict(totals),flush=True)

    rows=list(csv.DictReader(text(d/'timings.csv').splitlines()))
    assert len(rows)==18
    path=[list(map(F,v)) for v in json.loads(text(data/'path.json'))['V']]
    arms={k:list(map(F,v)) for k,v in json.loads(text(data/'projection.json')).items()}
    mean=lambda a,b:[(x+y)/2 for x,y in zip(a,b)]
    arms['control_mid']=mean(arms['p'],arms['q'])
    sensor=dict(p=path[0],control_p=path[0],handoff1=path[1],handoff2=path[2],
                q=path[3],mid=mean(path[1],path[2]))
    for row in rows:
        smt=d/row['query']
        s=smt.parent.name
        nd=s=='sensor_handoff_8d'
        B,W,_=read(data/(s+('.rstmt' if nd else '.stmt')))
        W=bands(W)
        center,num,den=smt.stem.rsplit('_',2)
        eps=F(int(num),int(den))
        assert eps==F(row['radius'])
        pin=(sensor if nd else arms)[center]
        box=hull(pin,pin,eps)
        assert inside(box,B)
        R=image(box)
        check_query(smt,R,W)
        violation=solve(W,R)[0] is not None
        assert row['bnb']==('UNSAFE' if violation else 'SAFE')
        assert row['z3']==('sat' if violation else 'unsat')
        decision(smt,row['z3'])
    assert totals==dict(unsat=79,sat=25) and seen==set(d.rglob('*.smt2'))
    print('PASS 103 floating-point tests and one box exit',dict(totals))
    print('C++ and live Z3 replay' if live else 'Exact reconstruction against saved solver responses')
