"""Verify an independent Lean 4.37.0 submission or the full research release."""
import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parent
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
EXCLUDED = {".git", ".lake", "__pycache__", "rerun", "bridge", "critical_layers", "artifacts", "docs", "tcs_tm_extension"}
ROLES = {
    "Endpoint": ("Unified.PromiseLanguages", ()),
    "FMSD": ("RN32Proof", ("Main", "MarginMain", "CoupledMain", "ReferenceMain")),
    "TCS": ("RoundedGuards", ("EmitMain", "RowsMain")),
    "Research": ("RoundedGeometry", ("Main", "MarginMain", "CoupledMain", "ReferenceMain", "EmitMain", "RowsMain", "RoundedMain")),
}

def sources(d):
    return {p.relative_to(d).as_posix():p for p in d.rglob("*") if p.is_file()
            and not EXCLUDED.intersection(p.relative_to(d).parts) and p!=d/"SHA256SUMS"}

def hash_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def sums(d):
    return "".join(hash_file(p)+"  "+n+"\n" for n,p in sorted(sources(d).items()))

def check_sums(d):
    for py_path in sorted(d.rglob("*.py")):
        if {".git", ".lake", "__pycache__", "rerun", "out"}.intersection(py_path.relative_to(d).parts):
            continue
        ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    actual = sums(d)
    wanted = (d/"SHA256SUMS").read_text(encoding="utf8")
    if actual != wanted:
        bad = sorted(set(actual.splitlines()) ^ set(wanted.splitlines()))
        raise ValueError("Changed, extra or missing files: " + str(bad[:6]))
    return len(wanted.splitlines())

def modules(d):
    out = {}
    for n, p in sources(d).items():
        if not n.endswith(".lean"):
            continue
        rel = n[:-5]
        for prefix in ("RoundedGuards/", "cli/"):
            if rel.startswith(prefix):
                rel = rel[len(prefix):]
                break
        out[rel.replace("/", ".")] = p
    return out

def closure(ms, roots):
    seen = set()
    def visit(name):
        if name in seen or name in ("Std", "Init", "Lake") or name.startswith("Init."):
            return
        if name not in ms:
            raise ValueError("Missing module "+name)
        seen.add(name)
        body = ms[name].read_text(encoding="utf-8-sig")
        for imported in re.findall(r"^import\s+(\S+)", body, re.M):
            visit(imported)
    for n in roots:
        visit(n)
    return seen

def inventory(d):
    info = json.loads((d/"release.json").read_text(encoding="utf8"))
    lib, wrappers = ROLES[info["package"]]
    ms = modules(d)
    whole = closure(ms,[lib])
    if set(ms)-whole != set(wrappers)|{"Audit","lakefile"}:
        raise ValueError("Unexpected project module set")
    if closure(ms,wrappers)-set(wrappers)-whole:
        raise ValueError("Extra dependency of an executable")
    if closure(ms,["Audit"]) != whole|{"Audit"}:
        raise ValueError("Audit imports the wrong root")
    if lib != info["root"] or sorted(whole) != info["modules"]:
        raise ValueError("Dependency inventory mismatch")
    return info

def names(d):
    return re.findall(r"^#print axioms (\S+)", (d/"Audit.lean").read_text(encoding="utf8"),re.M)

def audit(d, s):
    expected = names(d)
    seen = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",s)
    if sorted(expected) != sorted(n for n,_ in seen) or len(expected)!=len(set(expected)) or not expected:
        raise ValueError("Missing or duplicate axiom reports")
    for name,ax in seen:
        bad = set(ax.replace(",", " ").split()) - ALLOW
        if bad:
            raise ValueError((name,bad))
    return len(seen)

def checks(info, proofs):
    lib,role=info["root"],info["package"]
    yield "build",["lake","build"]
    yield "fresh",["lake","env","leanchecker","-v","--fresh",lib]
    yield "paranoid",["lake","env","leanchecker-paranoid","-v","--fresh",lib]
    yield "audit",["lake","env","lean","Audit.lean"]
    if proofs or role=="Endpoint":
        return
    if role=="Research":
        yield "reference",[sys.executable,"-B","tests/reference.py"]
        yield "rounding",[sys.executable,"-B","tests/rounding.py"]
    if role!="TCS":
        yield "specialized",[sys.executable,"-B","tests/reference.py"]
        yield "certificates",[sys.executable,"-B","tests/replay.py"]
    if role!="FMSD":
        yield "words",[sys.executable,"-B","tests/compare_words.py"]
        yield "rows",[sys.executable,"-B","tests/compare_rows.py"]

def validate(d, info, tag, s):
    if tag=="audit":
        if audit(d,s)!=info["audit_count"]:
            raise ValueError("Audit count mismatch")
    elif tag=="build":
        if "warning:" in s or "Build completed successfully" not in s:
            raise ValueError("Review build log")
    elif tag in {"fresh","paranoid"}:
        if "replaying "+info["root"]+" with --fresh" not in s:
            raise ValueError("Missing kernel replay confirmation")
    elif tag=="certificates":
        if "PASS 19 expected decisions" not in s or s.count("REJECT")!=6:
            raise ValueError("Incomplete certificate replay")
    elif tag in {"reference","specialized"}:
        if "PASS 8 exact endpoint answers" not in s or "PASS rational seam" not in s:
            raise ValueError("Incomplete endpoint checks")
    elif tag=="words":
        if "PASS Lean/Python 75 formulas, 225 lists, 50610 rectangles, 202440 endpoint ranks; invalid literal rejected" not in s:
            raise ValueError("Incomplete table comparison")
    elif tag=="rows":
        if "PASS rows 426 layouts, 852 tracks, 40384 endpoint ranks, 4 invalid inputs rejected" not in s:
            raise ValueError("Incomplete parallel and serial comparison")
    elif tag=="rounding":
        if "PASS 7700 rank comparisons, 1540 midpoints, 5 malformed rows rejected" not in s:
            raise ValueError("Incomplete boundary checks")

def verify(d, *, proofs=False, serial=False):
    total = perf_counter()
    count=check_sums(d)
    info=inventory(d)
    print("PASS", info["package"],info["revision"][:12],count,"files,",len(info["modules"]),"modules",flush=True)
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled")
    env = dict(os.environ, PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1")
    for key in ["LEAN_PATH","LEAN_SRC_PATH","PYTHONOPTIMIZE","PYTHONPATH"]:
        env.pop(key,None)
    if env.get("LEAN_BIN"):
        env["PATH"]=env["LEAN_BIN"]+os.pathsep+env["PATH"]
    clean=not (d/".lake").exists()
    logdir=d/"rerun"
    logdir.mkdir(exist_ok=True)
    v = subprocess.check_output(["lake","env","lean","--version"],cwd=d,text=True,env=env).strip()
    if not re.search(r"version 4\.37\.0\b",v):
        raise RuntimeError("Expected Lean 4.37.0, got "+v)
    print(v,flush=True)
    def step(job):
        tag,cmd=job
        context=env.copy()
        if tag in {"reference","specialized"}:
            context["ENDPOINT_EXE"]="rn32_reference" if tag=="specialized" else "rounded_reference"
        print("Running",tag,flush=True)
        t=perf_counter()
        p=subprocess.run(cmd,cwd=d,env=context,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        elapsed=round(perf_counter()-t,3)
        s=p.stdout.decode("utf8","replace").replace("\r\n","\n")
        (logdir/(tag+".log")).write_text(s,encoding="utf8",newline="\n")
        if p.returncode:
            print(s[-2400:],file=sys.stderr)
            raise RuntimeError(tag+" failed with exit status "+str(p.returncode))
        validate(d,info,tag,s)
        row=dict(step=tag,seconds=elapsed,exit_code=p.returncode,log=tag+".log",
                 argv=["python",*cmd[1:]] if cmd[0]==sys.executable else cmd)
        if tag in {"reference","specialized"}:
            row["ENDPOINT_EXE"]=context["ENDPOINT_EXE"]
        print("PASS",tag,elapsed,"s",flush=True)
        return row
    jobs=list(checks(info,proofs))
    rows=[step(jobs[0])]
    # Both complete --fresh replays still run, each in its own process.
    # A third lane runs the audit and the native regressions in sequence.
    if serial:
        rows.extend(map(step,jobs[1:]))
    else:
        with ThreadPoolExecutor(max_workers=3) as workers:
            a,b=[workers.submit(step,job) for job in jobs[1:3]]
            tail=workers.submit(lambda:[step(job) for job in jobs[3:]])
            rows.extend([a.result(),b.result(),*tail.result()])
    if not proofs and info["package"]=="Research":
        if (logdir/"reference.log").read_bytes()!=(logdir/"specialized.log").read_bytes():
            raise ValueError("Solver output mismatch")
    check_sums(d)
    result=dict(package=info["package"],revision=info["revision"],lean=v,
                python=platform.python_version(),platform=platform.platform(),clean_build=clean,
                project_modules=len(info["modules"]),public_declarations=info["audit_count"],
                proofs_only=(proofs or info["package"]=="Endpoint"),serial=serial,checks=rows,total_seconds=round(perf_counter()-total,3))
    (logdir/"results.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8",newline="\n")
    print("PASS",info["package"],info["audit_count"],"axiom reports, total",result["total_seconds"],"s",flush=True)
    return result

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    m=ap.add_mutually_exclusive_group()
    m.add_argument("--integrity",action="store_true",help="check only hashes and module inventory")
    m.add_argument("--proofs",action="store_true",help="build and run proofs without native tests")
    ap.add_argument("--serial",action="store_true",help="run both kernel replays and all tests sequentially")
    args=ap.parse_args()
    if args.integrity:
        n=check_sums(ROOT)
        info=inventory(ROOT)
        print("PASS",info["package"],n,"files,",len(info["modules"]),"project modules")
        return
    verify(ROOT,proofs=args.proofs,serial=args.serial)

if __name__=="__main__":
    main()
