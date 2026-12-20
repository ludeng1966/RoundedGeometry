"""CriticalLayers release verifier. No downloads and no third-party Python modules."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from time import perf_counter
from datetime import datetime, timezone
from collections import Counter
import argparse
import hashlib
import json
import os
import platform
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LIB = "CriticalLayers"
BASE = "1f21615719a319d6b63924112ff5a48355fcecb218202179f0f02752d1636e4c"
EXCLUDE = {".lake","__pycache__","rerun",".git"}
ALLOW = {"propext","Classical.choice","Quot.sound"}
DECL = re.compile(r"^(?:@\[.*?\]\s*)?(?:noncomputable )?(def|abbrev|structure|theorem|lemma|inductive|instance|class|opaque)\s+([^ \(:{]+)")
AUDIT = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8-sig")


def store(path, data):
    path.write_text(data, encoding="utf-8",newline="\n")


def report(path, data):
    store(path,json.dumps(data,indent=2,ensure_ascii=False)+"\n")


def files(root):
    out={}
    for current, dirs, names_here in os.walk(root):
        dirs[:]=[d for d in dirs if d not in EXCLUDE]
        for name in names_here:
            p=Path(current)/name
            if p!=root/"SHA256SUMS":
                out[p.relative_to(root).as_posix()]=p
    return out


def sums(root):
    return "".join(sha(p)+"  "+n+"\n" for n,p in sorted(files(root).items()))


def check_hashes(root):
    current = sums(root)
    expected = read(root/"SHA256SUMS")
    if current!=expected:
        bad = sorted(set(current.splitlines()) ^ set(expected.splitlines()))
        raise RuntimeError(f"Changed, extra or missing files in {root.name}: {bad[:6]}")
    return len(expected.splitlines())


def source_set(root):
    return {n:p for n,p in files(root).items()
            if not n.startswith(("Baseline/","records/")) and
            (n.endswith((".lean",".py",".csv")) or n in {"lake-manifest.json","lean-toolchain"})}


def revision(root):
    payload = BASE+"\n"+"".join(sha(p)+"  "+n+"\n" for n,p in sorted(source_set(root).items()))
    return hashlib.sha256(payload.encode("utf8")).hexdigest()


def imports(path):
    return re.findall(r"^import[ \t]+(\S+)[ \t]*$",read(path),re.M)


def modules(root):
    return {n[:-5].replace("/","."):p for n,p in source_set(root).items()
            if n.endswith(".lean") and (n==LIB+".lean" or n.startswith(LIB+"/"))}


def declarations(root):
    for module,path in sorted(modules(root).items()):
        for line,s in enumerate(read(path).splitlines(),1):
            if m:=DECL.match(s):
                yield module,line,*m.groups()


def names(path):
    return re.findall(r"^#print axioms (\S+)",read(path),re.M)


def print_names(root):
    return re.findall(r"^#print (?!axioms )(\S+)",read(root/"Review.lean"),re.M)


def source_checks(root):
    base = json.loads(read(root/"Baseline"/"release.json"))
    require(base["revision"]==BASE and base["version"]=="2.3.0" and
        len(base["modules"])==268 and base["audit_count"]==887, "Wrong frozen base")
    check_hashes(root/"Baseline")
    graph = modules(root)
    reachable, outside = set(), set()
    def visit(mod):
        if mod in reachable:
            return
        if not (mod==LIB or mod.startswith(LIB+".")):
            outside.add(mod)
            return
        require(mod in graph,"Missing module "+mod)
        reachable.add(mod)
        for dep in imports(graph[mod]):
            visit(dep)
    visit(LIB)
    require(set(graph)==reachable, "Unreachable project module")
    require(all((root/"Baseline"/(m.replace(".","/")+".lean")).is_file()
                for m in outside),"Unknown direct import")
    require(imports(root/"Review.lean")==[LIB] and imports(root/"Audit.lean")==[LIB],
            "Review and Audit must import only CriticalLayers")
    bad = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|partial_fixpoint|ofReduceBool|ofReduceNat|run_meta)\b|#eval\b|#reduce\b|set_option\s+(?:debug|allowUnsafeReducibility|autoImplicit)\b")
    for p in [*graph.values(),root/"Review.lean",root/"Audit.lean"]:
        require(not bad.search(read(p)),"Check disallowed token in "+p.name)
    require("lean4:v4.37.0" in read(root/"lean-toolchain"),"Unexpected toolchain pin")
    return sorted(reachable),sorted(outside)


def describe(root):
    ms,dependencies = source_checks(root)
    return dict(package=LIB,version="1.0.0",revision=revision(root),
                fingerprint="SHA256 of baseline revision and sorted SHA256 source lines. UTF-8 with LF.",
                baseline=dict(version="2.3.0",revision=BASE,modules=268,audit=887,
                              sha256sums=sha(root/"Baseline"/"SHA256SUMS")),
                root=LIB,lean="4.37.0",modules=ms,baseline_imports=dependencies,
                counts=dict(Counter(d[2] for d in declarations(root))),
                audit_count=len(names(root/"Audit.lean")),review_declarations=len(print_names(root)),
                review_audit_count=len(names(root/"Review.lean")),sources=sorted(source_set(root)))


def scan_axioms(raw,expected):
    rows=AUDIT.findall(raw)
    require(len(set(expected))==len(expected)>0 and sorted(expected)==sorted(n for n,_ in rows),
            "Incomplete or duplicate axiom reports")
    ret={}
    for name,axs in rows:
        a=set(axs.replace(","," ").split())
        require(a<=ALLOW,f"Unapproved axioms for {name}, {a}")
        ret[name]=a
    return ret


def inventory(root,raw,audit):
    modules_cache=modules(root)
    mods,decls,visible=set(),{},{}
    counts=Counter()
    totals=[]
    for line in raw.splitlines():
        if line.startswith("M|"):
            mods.add(line[2:])
        elif line.startswith("N|"):
            totals.append(int(line[2:]))
        elif line.startswith("D|"):
            _,mod,ln,kind,name,hidden,ax=line.split("|")
            require(kind not in {"axiom","opaque","quot"} and name not in decls, line)
            require(mod in modules_cache and hidden in {"true","false"},line)
            a=set(ax.split(",")) if ax else set()
            require(a<=ALLOW,"Unexpected dependency "+line)
            decls[name]=(mod,int(ln),kind,a)
            if hidden=="false":
                visible[name]=a
                counts[kind]+=1
        else:
            require(not line.strip(),"Unexpected metaprogram output "+line)
    require(totals==[len(decls)] and mods==set(modules_cache),"Imported environment differs")
    require(visible==audit,"Compiled non-internal declaration and #print axioms sets differ")
    # Check names and line positions of all hand-written declarations against the environment.
    by_site={}
    for name in visible:
        mod,ln,kind,_=decls[name]
        by_site.setdefault((mod,ln),[]).append((name,kind))
    listed=[]
    for mod,ln,kind,short in declarations(root):
        expected={"structure":"inductive","abbrev":"def","lemma":"theorem"}.get(kind,kind)
        hits=[n for n,k in by_site.get((mod,ln),()) if k==expected and n.endswith("."+short)]
        require(len(hits)==1,f"Source declaration omitted from audit {mod}:{ln} {short}")
        listed.extend(hits)
    require(len(listed)==len(set(listed)),"Duplicate source binding")
    return dict(constants=len(decls),non_internal=len(visible),by_kind=dict(sorted(counts.items())),
                named_source=len(listed),handwritten_theorems=sum(k=="theorem" for _,_,k,_ in declarations(root)),
                internal=len(decls)-len(visible),allowed=sorted(ALLOW))


def review(root,text):
    printed = re.findall(r"^(?:def|theorem|structure|abbrev) ([^ :]+)",text,re.M)
    require(printed==print_names(root),"Missing or reordered printed declarations")
    scan_axioms(text,names(root/"Review.lean"))
    require("sorryAx" not in text and "native_decide" not in text, "Review trust check")
    # Ordered fragments in the actual printed type or body. Keep the full raw output too.
    sections=re.split(r"^(?=(?:theorem|def|structure|abbrev) )",text,flags=re.M)[1:]
    data=dict(zip(printed,sections))
    def ordered(key,*parts):
        s=data[key]
        if s.startswith("theorem "):
            s=re.split(r" :=\n\S",s,maxsplit=1)[0]
        s=" ".join(s.split())
        for part in parts:
            require(part in s,"Missing review clause for "+key+" / "+part)
            s=s.split(part,1)[1]
    ordered("Readback.passes","ratLineD","∃ v","Readback.rn","∃ w","w ∈ U.words","∀ (g",
            "Readback.rn","Readback.value32 K (v 0) + Readback.value32 K (v g.b)","g.lo ≤ j","j ≤ g.hi")
    ordered("Readback.rn","Rank.K binary32","RealAxis.wall","Rank.even","RealAxis.wall","Rank.even")
    ordered("Readback.direction_A","CompleteD K","0 < d","0 ≤ a","a < b","∃ c R","Readback.field",
            "Readback.continuous","Readback.retracts","R v (R u x)","R u (R v x)",
            "c (R v x) - c (R u x) ≤ e","R b x i - x i","δ ≤ e","b - u","b - u")
    ordered("Readback.direction_B","CompleteD K","2 ≤ n","∃ lo hi pins port make c",
            "∀ (a : Partition n)","make a","Readback.passes U","U.input k = binary32","U.words.length",
            "Readback.field S c","Readback.closed S 3","if r = 0 then S else Readback.limit S r",
            "Readback.path","r = 5 / 2 ∧ a.rel i j","U.diagram.solve","some (3, true)","some (5 / 2")
    ordered("Readback.forced","r < c p","r < c q","(y - x) / 2 = r","↔ t ≤ r","↔ t < r")
    ordered("CriticalLayers.Station.enhanced_universality","2 ≤ n","SameTower","enhanced","CanRead","bell n ≤ 2 ^ bits")
    ordered("CriticalLayers.Station.Graph.physical_graph","0 ≤ r","r ≤ 3","Strong 0 1","PhysicalGraph")
    ordered("Readback.ordinary","Readback.field S c","Readback.field U c","U x → U y","0 < r",
            "(y - x) / 2 = r","Readback.closed S r p","Readback.closed S r q","fun x => r ≤ c x")
    ordered("Readback.readable","∃ read","∀ (d","(pins :","(c :","(S :","Readback.field S c","∃ m",
            "∀ (t :","0 ≤ r","all = true ∨ i ≠ j","read d pins c m t i j","Readback.path")
    ordered("Readback.simultaneous","CompleteD K","(n q : Nat)","false ↔ bell n ≤ q","true ↔ bell n * 2 ^ n ≤ q")
    ordered("Readback.two_events","0 < n","Capacity.size n * 2","∃ lo hi pins make c","SameTower",
            "∀ (a : Partition n) (b : Fin n → Bool)","Readback.passes U","binary32","U.words.length = N * N",
            "Readback.field S c","∀ (r : K)","Readback.closed S r","Readback.strict S r","if r = 0 then S",
            "Readback.path","r = 3 ∧ b i = true","r = 5 / 2 ∧ a.rel i j","U.diagram.solve","some (3, b i)")
    ordered("Readback.numeric","∃ read","∀ (d","0 < d","(P : Program d)","P.diagram.solve","Prod.fst",
            "getD 0","∃ m","all = true ∨ i ≠ j","read H m i j = T i j")
    ordered("Readback.minimum_widths","CompleteD K","(n k : Nat)","false ↔","offWidth n ≤ k","true ↔","offWidth n + n ≤ k")
    ordered("CriticalLayers.FiltrationCode.Nested.decode","Nested strong middle weak","∀ (r : T)","unpack strong weak",
            "pack strong middle","(middle r).rel i j")
    ordered("CriticalLayers.FiltrationCode.Solver.transport","0 < d","P Q : Program d","FieldOf P.Region c",
            "FieldOf Q.Region c","answers Q pins","heights","answers P pins","sendOff T < bell n",
            "send T < bell n * 2 ^ n","i ≠ j","readOff H","read H")
    ordered("CriticalLayers.FiltrationCode.Solver.same_cost","∀ (all : Bool)","Recovery K n q all ↔","TableRecovery n q all")
    ordered("Readback.realization","CompleteD K","0 ≤ H i j","∃ lo hi W p c build","p i = p j",
            "∀ (B :","OnGrid W (build B)","Readback.field (build B) c","0 ≤ r","Readback.path",
            "Readback.closed (build B) r","r < H i j ∨ r = H i j ∧ B i j = true",
            "Readback.smaller H B i j j i","Readback.smaller H B i j i k ∨ Readback.smaller H B j k i k")
    ordered("Readback.needed","Profile.checkHeight H = true","∃ lo hi W p c build","Readback.field (build B) c",
            "t < Profile.messages H full","Profile.readLocal H full t","Exact (build","heights T = H",
            "Profile.sendLocal T full = t","∃ read","∀ (B :","Profile.Coherent","∃ m","0 ≤ r",
            "full = true ∨ i ≠ j","read m r i j","Readback.path","width (Profile.messages H full) ≤ k")
    ordered("Readback.local_round_trip","Profile.check T = true","Prod.fst","getD 0","Profile.sendLocal T full",
            "t < Profile.messages H full","full = true ∨ i ≠ j","Profile.readLocal H full t i j = T i j")
    ordered("CriticalLayers.Profile.local_inverse","Profile.Good R","t < Profile.messages R full",
            "Profile.readLocal R full t","Profile.check T = true","heights T = R","Profile.sendLocal T full = t")
    ordered("CriticalLayers.Profile.adaptive","Profile.checkHeight R = true","Profile.messages R full ≤",
            "alphabetSize n full","Profile.CanRecover R full (2 ^ k) ↔","width (Profile.messages R full) ≤ k",
            "Profile.sendLocal T full <","Profile.readLocal R full (Profile.sendLocal T full) i j = T i j",
            "t < Profile.messages R full","Profile.sendLocal T full = t")
    ordered("Readback.synchronized","CompleteD K","Profile.checkHeight H = true",
            "width (Profile.messages H true) + (n + 1)","∃ lo hi W p c build","Readback.field (build B) c",
            "∀ (B D :","∃ F","F (F x) = x","Readback.cube (F x) r (F y) ↔ Readback.cube x r y",
            "c (F x) = c x","build B x ↔ build D (F x)","mode.track (build B) t x ↔ mode.track (build D) t (F x)",
            "0 ≤ r → ∃ N, ∀ (B :","Components (mode.track (build B) r) N","heights T = H","Profile.check T = true",
            "∃ read","Profile.Coherent","∃ m","read m r i j","Readback.path","width (Profile.messages H full) ≤ k")
    ordered("CriticalLayers.Profile.numerical_tower","Profile.checkHeight R = true",
            "width (Profile.messages R true)","∃ lo hi W p c build","FieldOf (build B) c","Profile.Orthant.Twin",
            "∃ N, ∀ (B :","Components (m.track (build B) r) N","heights T = R","Profile.check T = true",
            "t < Profile.messages R full","Profile.readLocal R full t","Profile.sendLocal T full = t",
            "Profile.CanQuery (Profile.embed K R) full (2 ^ l) build p ↔","width (Profile.messages R full) ≤ l")
    ordered("CriticalLayers.Profile.Orthant.cover_iff","Profile.Good H","Profile.Orthant.Cover H k ↔",
            "width (Profile.messages H true) ≤ k")
    return dict(printed=len(printed),reports=len(names(root/"Review.lean")),ordered_checks=24)

def validate_codec(folder):
    x=json.loads(read(folder/"codec.json"))
    require(x["status"]=="PASS" and x["ordinals"]==278 and x["full_tables"]==14946 and
            x["entry_checks"]==513546 and x["off_entry_checks"]==7344 and len(x["rejected"])==11,
            "Incomplete integer codec tests")
    require(x["large_count"]["off_bits"]==385 and x["large_count"]["full_bits"]==485 and
            x["demo"]==dict(n=5,off=44,full=1432,local_off=13,local_full=131) and
            x["nested"]==dict(n=3,off=2,full=23,local_off=1,local_full=2) and
            x["stress"]["n"]==16 and x["stress"]["entries"]==256,"Codec examples")
    require(len(read(folder/"ranks.tsv").splitlines())==278 and
            "PASS round trip" in read(folder/"demo.txt"),"Missing codec trace")
    return x


def validate_profiles(folder):
    x=json.loads(read(folder/"adaptive.json"))
    require(x["status"]=="PASS" and x["counts"]==dict(matrices=769,valid=110,invalid=659,
            candidates=81839,full=2598,off=465),"Fixed-profile coverage")
    require(x["geometry"]==dict(heights=14,spaces=91,geometric_runs=546,geometric_queries=2184,
            centre_cells=770690,safe_cells=39320,face_contacts=129379,corners=54797),"Profile geometry")
    for label,off,full in (("demo",20,180),("nested",4,32),("roof",2,8),("ties",15,52),("separate",8,128)):
        v=x["samples"][label]
        require((v["off"],v["full"],v["off_bits"],v["full_bits"])==
                (off,full,(off-1).bit_length(),(full-1).bit_length()),"Wrong profile "+label)
    for k in ("universal","local"):
        require(sorted(row[k] for row in x["roof"])==list(range(8)),"Incomplete roof cases")
    require("off_messages=20  full_messages=180  off_bits=5  full_bits=8" in read(folder/"events.txt"),
            "Profile inspection")
    rows=[line.split("\t") for line in read(folder/"fixed.tsv").splitlines()]
    require(len(rows)==len(set(r[0] for r in rows))==769,"Profile trace")
    ok=[r for r in rows if r[3]=="true"]
    require(len(ok)==110 and all(len(r)==8 for r in ok),"Accepted profiles")
    for idx,expected in ((4,465),(6,2598)):
        require(all(int(r[idx])==len(set(r[idx+1].split(","))) for r in ok) and
                sum(int(r[idx]) for r in ok)==expected,"Missing or duplicate rank")
    return x


def validate_orthants(folder):
    x=json.loads(read(folder/"orthants.json"))
    require(x["status"]=="PASS" and x["totals"]==dict(addresses=115,tables=100,address_actions=5253,
            grid_actions=89,centre_cells=76802487,safe_cells=194832,contacts=3475668,corners=2734140,grids=13),
            "Reflection tests")
    require(len(read(folder/"addresses.tsv").splitlines())==115,"Copy trace")
    require([(g["name"],g["r"],len(g["instances"])) for g in x["geometry"]]==
            [("sym-2-0","0",5),("roof","5/2",8)],"Missing geometry")
    for group in x["geometry"]:
        a=group["instances"]
        require(group["dimension"]==6 and {v["components"] for v in a}=={12} and
                {v["positive_components"] for v in a}=={1,2} and
                len(set((v["safe_cells"],v["contacts"],v["corners"]) for v in a))==1,
                "Wrong component or incidence data")
    return x["totals"]


def validate_test_report(folder):
    x=json.loads(read(folder/"summary.json"))
    for label,value in dict(status="PASS",programs=48,words=900,gates=6146,pins=166,assignments=278,
        track_runs=1872,empty_anchor=192,expanded_runs=1050,centre_cells=328004983364,
        safe_cells=4170119562,horizontal_cells=447856904,blocks=669384,contacts=5003730,
        folded_products=4136664,higher_codimension_contacts=3150078,truth_patterns=5321024,
        complete_chains=474,matrices=8235,off_diagonal_reads=257979,
        motion_checks=125280,corner_controls=3).items():
        require(x[label]==value,f"Unexpected {label}")
    y=json.loads(read(folder/"hierarchy.json"))
    for key in ("complete_chains","matrices","off_diagonal_reads"):
        require(sum(row[key] for row in y["cases"])==x[key],"Wrong nested partitions count")
    err=y["incorrect_merging"]
    require(err["n"]==3 and err["expected"]!=err["naive"],"Missing merger control")
    for mask in range(8):
        row=x["critical"]["roof-"+str(mask)]
        require(row["counts"]==[6,2,1] and
                [v is not None for v in row["at_three"]]==[bool(mask&1),bool(mask&2)],
                "Unexpected Roof data")
    require([e["partitions"] for e in x["bell"]]==[1,2,5,15,52,203],"Incomplete partitions")
    require(x["faults"]==["B-R3","B-R5a","B-R5b","B-R7a","B-R7b"],"Missing mutant")
    require(set(x["line"])=={f"A-R{i}" for i in range(1,5)},"Missing line test")
    require(x["permutation"]["fixed_label_changes"]>0,"Relabeling control")
    issues=json.loads(read(folder/"counterexamples.json"))
    for row in issues["controlled_faults"]:
        require(row["reference_cube"]!=row["mutant_cube"] and
                row["reference_point"]["output_ranks"],"Missing physical witness")
    require(len(issues["controlled_faults"])==5 and len(issues["equalities"])==6, "Wrong fault count")
    rows=[json.loads(s) for s in read(folder/"grid.jsonl").splitlines()]
    expected={(tag,r,m) for tag in x["critical"] for r in x["radii"] for m in x["tracks"]}
    require(len(rows)==len(expected)==1872 and {(v["name"],v["r"],v["track"]) for v in rows}==expected,
            "Grid coverage mismatch")
    for k in ("centre_cells","safe_cells","horizontal_cells","blocks","contacts",
              "higher_codimension_contacts","expanded_blocks","expanded_corners","truth_patterns","folded_products"):
        require(sum(v.get(k,0) for v in rows)==x[k],"Grid total "+k)
    return {k:x[k] for k in ("status","programs","words","gates","pins","assignments","track_runs",
           "centre_cells","safe_cells","horizontal_cells","truth_patterns","blocks","contacts",
           "higher_codimension_contacts","expanded_runs","motion_checks","faults","folded_products",
           "complete_chains","matrices","off_diagonal_reads")}


def validate(root,folder,tag,raw):
    require("error:" not in raw and "warning:" not in raw and "uncaught exception" not in raw,
            "Inspect "+tag)
    if tag=="build":
        require("Build completed successfully" in raw,"Build status missing")
    if tag in {"fresh","paranoid","review_fresh","review_paranoid"}:
        lib="Review" if tag.startswith("review_") else LIB
        require("replaying "+lib+" with --fresh" in raw,"Missing full replay marker for "+tag)
    if tag=="audit":
        scan_axioms(raw,names(root/"Audit.lean"))
    if tag in {"review","review_object"}:
        review(root,raw)
    if tag=="codec":
        require("PASS integer codec" in raw,"Integer codec did not finish")
        validate_codec(folder/"tests")
    if tag=="profiles":
        require("PASS fixed profiles" in raw,"Fixed profiles did not finish")
        validate_profiles(folder/"tests")
    if tag=="orthants":
        require("PASS signed coordinates" in raw,"Reflection tests did not finish")
        validate_orthants(folder/"tests")
    if tag=="regression":
        require("PASS exact product cells" in raw,"Finite tests did not finish")
        validate_test_report(folder/"tests")


def verify_logs(root,folder,proofs):
    ax=scan_axioms(read(folder/"audit.log"),names(root/"Audit.lean"))
    stats=inventory(root,read(folder/"inventory.log"),ax)
    checked=review(root,read(folder/"review.log"))
    tests=None if proofs else validate_test_report(folder/"tests")
    if tests is not None:
        tests["codec"]=validate_codec(folder/"tests")
        tests["profiles"]=validate_profiles(folder/"tests")
        tests["orthants"]=validate_orthants(folder/"tests")
    return stats,checked,tests


def recorded(root,info):
    folder=root/"records"
    if not (folder/"results.json").exists():
        return
    result=json.loads(read(folder/"results.json"))
    require(result["status"]=="PASS" and result["revision"]==info["revision"] and result["clean_build"] and not result["proofs_only"],
            "Records are from another revision or not clean")
    expected={"build","fresh","paranoid","inventory","audit","review","review_object",
              "review_fresh","review_paranoid","fixtures","regression","codec","profiles","orthants"}
    require(len(result["checks"])==len(expected) and {a["step"] for a in result["checks"]}==expected,
            "Incomplete record")
    require(read(folder/"review.log")==read(folder/"review_object.log"),"Different review records")
    for a in result["checks"]:
        require(a["exit_code"]==0, "Unsuccessful check")
        validate(root,folder,a["step"],read(folder/a["log"]))
    inv,reviewed,tests=verify_logs(root,folder,False)
    require((inv,reviewed,tests)==(result["environment"],result["readback"],result["regression"]),
            "Recorded totals differ")
    baseline=json.loads(read(folder/"baseline"/"results.json"))
    require(baseline["revision"]==BASE and baseline["clean_build"] and baseline["project_modules"]==268
            and baseline["public_declarations"]==887 and
            {v["step"] for v in baseline["checks"] if v["exit_code"]==0}=={"build","fresh","paranoid","audit"},
            "Baseline verification record")


def integrity(root):
    count=check_hashes(root)
    info=describe(root)
    require(info==json.loads(read(root/"release.json")),"Invalid source inventory or revision")
    recorded(root,info)
    print(f"PASS integrity, {count} manifest entries, {len(info['modules'])} library modules, "
          f"{info['audit_count']} #print axioms reports expected",flush=True)
    return info


def run(root,info,proofs,serial):
    start=perf_counter()
    timestamp=datetime.now(timezone.utc).isoformat()
    env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1",NO_COLOR="1")
    for var in ("LEAN_PATH","LEAN_SRC_PATH","PYTHONOPTIMIZE","PYTHONPATH"):
        env.pop(var,None)
    if env.get("LEAN_BIN"):
        env["PATH"]=env["LEAN_BIN"]+os.pathsep+env["PATH"]
    clean=not any(p.exists() for p in (root/".lake",root/"Baseline"/".lake"))
    folder=root/"rerun"
    folder.mkdir(exist_ok=True)
    # The directory may contain old logs. Only a fresh results.json marks success.
    report(folder/"results.json",dict(status="RUNNING",start_utc=timestamp,revision=info["revision"]))
    v=subprocess.check_output(["lake","env","lean","--version"],cwd=root,env=env,
                              text=True,encoding="utf8").strip()
    require(re.search(r"version 4\.37\.0\b",v),"Expected Lean 4.37.0, got "+v)
    print(v,flush=True)
    print("Clean initial caches:",clean,flush=True)

    def step(tag,cmd):
        t=perf_counter()
        print("START",tag,flush=True)
        p=subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        raw=p.stdout.decode("utf-8").replace("\r\n","\n")
        log="fixtures.tsv" if tag=="fixtures" else tag+".log"
        store(folder/log,raw)
        elapsed=round(perf_counter()-t,3)
        require(p.returncode==0,f"{tag} exited {p.returncode}. Inspect rerun/{log}")
        validate(root,folder,tag,raw)
        print("PASS",tag,elapsed,"s",flush=True)
        return dict(step=tag,seconds=elapsed,exit_code=p.returncode,log=log,
                    argv=["python",*cmd[1:]] if cmd[0]==sys.executable else cmd)

    def kernel(kind,lib):
        tool="leanchecker-paranoid" if kind=="paranoid" else "leanchecker"
        tag=kind if lib==LIB else "review_"+kind
        return step(tag,["lake","env",tool,"-v","--fresh",lib])

    def checks():
        r=[step("inventory",["lake","env","lean","tests/Inventory.lean"]),
           step("audit",["lake","env","lean","Audit.lean"]),
           step("review",["lake","env","lean","Review.lean"]),
           step("review_object",["lake","env","lean","-o",".lake/build/lib/lean/Review.olean","Review.lean"])]
        require(read(folder/"review.log")==read(folder/"review_object.log"),"Review outputs differ")
        if not proofs:
            r.append(step("fixtures",["lake","env","lean","--run","tests/Emit.lean"]))
            r.append(step("regression",[sys.executable,"-B","tests/check.py","rerun/fixtures.tsv","rerun/tests"]))
            r.append(step("codec",[sys.executable,"-B","tests/codec.py","rerun/tests"]))
            r.append(step("profiles",[sys.executable,"-B","tests/profile_cases.py","rerun/tests"]))
            r.append(step("orthants",[sys.executable,"-B","tests/orthants.py","rerun/tests"]))
            if (root/"records"/"fixtures.tsv").exists():
                require(sha(root/"records"/"fixtures.tsv")==sha(folder/"fixtures.tsv"),
                        "Lean fixture output differs")
                for key in ("grid.jsonl","counterexamples.json","scalar.json","summary.json","hierarchy.json",
                            "codec.json","ranks.tsv","demo.txt","events.txt","fixed.tsv","adaptive.json",
                            "addresses.tsv","orthants.json"):
                    require(sha(root/"records"/"tests"/key)==sha(folder/"tests"/key),"Different "+key)
        return r

    steps=[step("build",["lake","build",LIB])]
    kinds=("fresh","paranoid")
    if serial:
        steps.extend(kernel(k,LIB) for k in kinds)
        steps.extend(checks())
        steps.extend(kernel(k,"Review") for k in kinds)
    else:
        with ThreadPoolExecutor(max_workers=3) as pool:
            replay=[pool.submit(kernel,k,LIB) for k in kinds]
            more=pool.submit(checks)
            steps.extend(f.result() for f in replay)
            steps.extend(more.result())
            extra=[pool.submit(kernel,k,"Review") for k in kinds]
            steps.extend(f.result() for f in extra)
    inv,reviewed,tests=verify_logs(root,folder,proofs)
    check_hashes(root)
    result=dict(status="PASS",revision=info["revision"],baseline=BASE,lean=v,python=platform.python_version(),
            platform=platform.platform(),start_utc=timestamp,end_utc=datetime.now(timezone.utc).isoformat(),
            clean_build=clean,proofs_only=proofs,serial=serial,library_modules=len(info["modules"]),
            environment=inv,readback=reviewed,regression=tests,checks=steps,seconds=round(perf_counter()-start,3))
    report(folder/"results.json",result)
    print("PASS",LIB,info["revision"],"total",result["seconds"],"s",flush=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument("--integrity",action="store_true",help="verify hashes, inventories and archived results only")
    mode.add_argument("--proofs",action="store_true",help="skip execution of new finite tests")
    p.add_argument("--serial",action="store_true",help="avoid parallel kernel replays")
    opts=p.parse_args()
    require(sys.version_info>=(3,10) and __debug__, "Use Python 3.10+ without -O")
    info=integrity(ROOT)
    if not opts.integrity:
        run(ROOT,info,opts.proofs,opts.serial)


if __name__=="__main__":
    main()
