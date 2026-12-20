"""Export standalone proof projects from the checked research source tree."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import zipfile

import verify

HERE=Path(__file__).resolve().parent
BINS={"Main":"rn32_dag_checker", "MarginMain":"rn32_margin_checker",
      "CoupledMain":"rn32_fiber_checker","ReferenceMain":"rn32_reference",
      "EmitMain":"guard_words","RowsMain":"row_words","RoundedMain":"rounded_reference"}
PAPERS=("FMSD","TCS")

def revision(ms):
    # Includes the roots, the dependency closure and the seven IO adapters.
    h=hashlib.sha256()
    for name,p in sorted(ms.items()):
        if name not in {"Audit","lakefile"}:
            h.update((name+"\0"+hashlib.sha256(p.read_bytes()).hexdigest()+"\n").encode("utf8"))
    return h.hexdigest()

def put(p,s):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(s,encoding="utf8",newline="\n")

def copy(p,q):
    q.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(p,q)

def lakefile(role, proof):
    lib, wrappers = verify.ROLES[role]
    groups = {"GeometryCore":[], "RN32Proof":[], "RoundedGuards":[],
              "Unified":[], "RoundedGeometry":[]}
    for name in sorted(proof):
        top=name.split('.')[0]
        groups[top if top in groups else "RoundedGuards"].append(name)
    rows=["import Lake","open Lake DSL","package RoundedGeometry where",'  version := v!"2.4.0"']
    for group,ns in groups.items():
        if not ns:
            continue
        pre="@[default_target] " if group==lib or (role=="Endpoint" and group=="Unified") else ""
        roots=[group] if group in ns and group!="RoundedGuards" else ns
        rows.append(pre+"lean_lib "+group+" where")
        if group=="RoundedGuards":
            rows.append('  srcDir := "RoundedGuards"')
        rows.append("  roots := #[")
        for i in range(0,len(roots),5):
            rows.append("    "+", ".join(chr(96)+n for n in roots[i:i+5])+("," if i+5<len(roots) else ""))
        rows.append("  ]")
    for w in wrappers:
        rows.extend(["@[default_target] lean_exe "+BINS[w]+" where",'  srcDir := "cli"',"  root := "+chr(96)+w])
    return "\n".join(rows)+"\n"

def audit_text(d,role):
    lib,_=verify.ROLES[role]
    text=(d/"Audit.lean").read_text(encoding="utf8")
    if role=="Research":
        return text
    if role=="Endpoint":
        names="\n".join("#print axioms "+n for n in verify.names(d)
                        if n.startswith("Unified.Rails.Endpoint."))
        if not names:
            raise ValueError("The endpoint audit is missing")
        return "import "+lib+"\n\n"+names+"\n"
    names=text.split("-- "+role+"\n",1)[1].split("\n-- ",1)[0].strip()
    return "import "+lib+"\n\n"+names+"\n"

def common(d,dest,role,ms):
    lib,wrappers=verify.ROLES[role]
    proof=verify.closure(ms,[lib])
    total=verify.closure(ms,[lib,*wrappers])
    if total != proof|set(wrappers):
        raise ValueError("An executable depends on modules outside its theory")
    for name in sorted(total):
        copy(ms[name],dest/ms[name].relative_to(d))
    for n in ["lean-toolchain","lake-manifest.json","verify.py","verify.cmd","verify.sh"]:
        copy(d/n,dest/n)
    for paper in PAPERS:
        if role in (paper,"Research","Endpoint"):
            copy(d/("LICENSE-"+paper),dest/("LICENSE-"+paper))
    (dest/"verify.sh").chmod(0o755)
    tests=d/"tests"
    files=[]
    if role not in ("TCS","Endpoint"):
        files.extend([tests/"reference.py",tests/"replay.py",*(tests/"data").glob("*")])
    if role not in ("FMSD","Endpoint"):
        files.extend(tests/n for n in ("compare_words.py","compare_rows.py","eight.py","eight_row.json","geometry.py"))
    if role=="Research":
        files.append(tests/"rounding.py")
    for p in files:
        if p.is_file():copy(p,dest/p.relative_to(d))
    put(dest/"lakefile.lean",lakefile(role,proof))
    put(dest/"Audit.lean",audit_text(d,role))
    meta=dict(package=role,version="2.4.0",revision=revision(ms),root=lib,
              modules=sorted(proof),executables={w:BINS[w] for w in wrappers},
              audit_count=len(verify.names(dest)))
    put(dest/"release.json",json.dumps(meta,indent=2)+"\n")
    return meta

def finalize(dest):
    put(dest/"SHA256SUMS",verify.sums(dest))
    verify.inventory(dest)
    return verify.check_sums(dest)

def export(d,dest,role,*,reuse_records=True):
    if dest.exists():
        raise FileExistsError(dest)
    if dest==d or d in dest.parents:
        raise ValueError("Use a new destination outside the source tree")
    ms=verify.modules(d)
    ms.pop("Probe",None)
    if set(ms) != verify.closure(ms,["RoundedGeometry",*verify.ROLES["Research"][1]])|{"lakefile","Audit"}:
        raise ValueError("Missing or unrelated Lean files in the research project")
    info=common(d,dest,role,ms)
    if role in ("Research","Endpoint"):
        for document in sorted((d/"proof").glob("*.md")):
            copy(document,dest/"proof"/document.name)
    if role=="Research":
        table=d/"release"/"Endpoint_THEOREMS.md"
        if not table.exists():
            table=table.with_suffix(".md.in")
        copy(table,dest/"ENDPOINT.md")
        for n in ["benchmark.py","export.py"]:
            copy(d/n,dest/n)
        for f in sorted((d/"release").rglob("*")):
            if f.is_file():
                target=dest/f.relative_to(d)
                if f.suffix==".md":
                    target=target.with_suffix(".md.in")
                copy(f,target)
        for paper in PAPERS:
            table=d/"release"/(paper+"_THEOREMS.md")
            if not table.exists():
                table=table.with_suffix(".md.in")
            table=table.read_text(encoding="utf8")
            count=audit_text(d,paper).count("#print axioms ")
            put(dest/(paper+"_THEOREMS.md"),table.replace("{{AUDIT}}",str(count)))
    elif reuse_records:
        rec=d/"release"/"records"/role
        if rec.is_dir():
            for f in rec.iterdir():
                if f.is_file():copy(f,dest/"records"/f.name)
    for base in ["README","THEOREMS"]:
        template=d/"release"/(role+"_"+base+".md.in")
        if not template.is_file():
            template=template.with_suffix("")
        raw=template.read_text(encoding="utf8")
        for k,v in {"REVISION":info["revision"],"ROOT":info["root"],
                    "MODULES":len(info["modules"]),"AUDIT":info["audit_count"]}.items():
            raw=raw.replace("{{"+k+"}}",str(v))
        put(dest/(base+".md"),raw)
    count=finalize(dest)
    print(role,info["revision"][:12],len(info["modules"]),"modules",info["audit_count"],"audits",count,"files")
    return info

def archive(src,path):
    """Use fixed names, times and permissions. No build products are archived."""
    verify.check_sums(src)
    files=verify.sources(src)
    files["SHA256SUMS"]=src/"SHA256SUMS"
    role=verify.inventory(src)["package"]
    with zipfile.ZipFile(path,"x",compression=zipfile.ZIP_DEFLATED,compresslevel=8) as z:
        for n,p in sorted(files.items()):
            obj=zipfile.ZipInfo("RoundedGeometry_"+role+"/"+n,(2026,1,1,0,0,0))
            obj.create_system=3
            obj.external_attr=(0o100755 if n=="verify.sh" else 0o100644)<<16
            z.writestr(obj,p.read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=8)
    with zipfile.ZipFile(path) as z:
        if z.testzip() is not None or len(z.namelist())!=len(files):
            raise ValueError("Archive CRC or file count failure")
    print(verify.hash_file(path),path.name)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--paper",choices=(*PAPERS,"Endpoint"),nargs="+",default=list(PAPERS))
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--recheck",action="store_true",
                   help="export from a working copy, rebuild each paper and regenerate all its records")
    args=p.parse_args()
    if args.recheck:
        info=json.loads((HERE/"release.json").read_text(encoding="utf8"))
        if info["package"]!="Research":
            sys.exit("Use a working copy of the research library.")
    else:
        verify.check_sums(HERE)
        info=verify.inventory(HERE)
        if info["package"]!="Research" or revision(verify.modules(HERE))!=info["revision"]:
            sys.exit("Use the unmodified research source bundle.")
    base=args.out.resolve()
    for role in args.paper:
        path=base/("RoundedGeometry_"+role)
        start=export(HERE,path,role,reuse_records=not args.recheck)
        if args.recheck:
            result=verify.verify(path)
            if result["revision"]!=start["revision"] or not result["clean_build"]:
                raise ValueError("Expected a clean verification for the new revision")
            for name in ["results.json",*(x["log"] for x in result["checks"])]:
                copy(path/"rerun"/name,path/"records"/name)
            finalize(path)
        if revision(verify.modules(HERE))!=start["revision"]:
            raise ValueError("Source changed while the package was being exported")
        archive(path,path.with_suffix(".zip"))

if __name__=="__main__":
    main()
