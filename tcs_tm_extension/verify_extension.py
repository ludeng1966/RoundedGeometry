"""Validate the tcs_tm_extension overlay against the unified repository root.

Supports:
  python -B tcs_tm_extension/verify_extension.py --integrity   # Fast hash/index check (no Lean needed)
  python -B tcs_tm_extension/verify_extension.py               # Full build, audits, regressions & dual --fresh replays

All build outputs go to tcs_tm_extension/out/ and logs go to tcs_tm_extension/rerun/.
"""
import argparse
import ast
import concurrent.futures
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

base = Path(__file__).resolve().parent
lib = base.parent
sys.path.insert(0, str(lib))
import verify

EXPECTED_REV = "b52c9d392483a9ff384d5ecefa34a3129778a6c7a3a8dc76df9357a8e3840085"
EXPECTED_PAPER_INDEX_SHA = "ae7015d785e166a77a48333dccc226f8ba33c9a0180ad9f494ebb1c354816ae0"
EXCLUDED_EXT = {"out", "rerun", "__pycache__"}


def ext_sources(d: Path) -> dict[str, Path]:
    return {
        p.relative_to(d).as_posix(): p
        for p in d.rglob("*")
        if p.is_file()
        and not EXCLUDED_EXT.intersection(p.relative_to(d).parts)
        and p != d / "SHA256SUMS"
    }


def check_ext_sums(d: Path) -> int:
    actual = "".join(verify.hash_file(p) + "  " + n + "\n" for n, p in sorted(ext_sources(d).items()))
    wanted = (d / "SHA256SUMS").read_text(encoding="utf-8")
    if actual != wanted:
        bad = sorted(set(actual.splitlines()) ^ set(wanted.splitlines()))
        raise ValueError("Changed, extra or missing files in tcs_tm_extension: " + str(bad[:8]))
    return len(wanted.splitlines())


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--integrity", action="store_true", help="verify SHA-256 manifests and build_fees without Lean")
    ap.add_argument("--write-index", action="store_true", help="regenerate ExtensionIndex.lean")
    args = ap.parse_args()

    if not __debug__:
        sys.exit("Checks require assertions. Disable Python optimization.")

    os.chdir(base)
    ext_count = check_ext_sums(base)
    base_count = verify.check_sums(lib)
    info = verify.inventory(lib)
    check(info["revision"] == EXPECTED_REV, "wrong baseline revision: " + info["revision"])
    check(verify.hash_file(base / "PaperIndex.lean") == EXPECTED_PAPER_INDEX_SHA, "PaperIndex.lean hash mismatch")
    for py_path in sorted(lib.rglob("*.py")):
        if {".git", ".lake", "__pycache__", "out", "rerun"}.intersection(py_path.relative_to(lib).parts):
            continue
        ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    fee_check = subprocess.run(
        [sys.executable, "-B", "-X", "utf8", "build_fees.py", "--check"],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
        errors="replace",
        check=True,
    ).stdout.strip()
    print(f"PASS integrity: {ext_count} extension files, {base_count} baseline files, {fee_check}", flush=True)
    if args.integrity:
        return

    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "PYTHONOPTIMIZE", "PYTHONPATH"):
        env.pop(key, None)
    if env.get("LEAN_BIN"):
        env["PATH"] = env["LEAN_BIN"] + os.pathsep + env["PATH"]
    lean_exe = shutil.which("lean", path=env.get("PATH"))
    if not lean_exe:
        sys.exit("Put Lean 4.37.0 (lean, lake, leanchecker, leanchecker-paranoid) on PATH or set LEAN_BIN.")

    out = base / "out"
    out.mkdir(exist_ok=True)
    logdir = base / "rerun"
    logdir.mkdir(exist_ok=True)

    rg_olean = lib / ".lake" / "build" / "lib" / "lean" / "RoundedGeometry.olean"
    if not rg_olean.is_file():
        lake_exe = shutil.which("lake", path=env.get("PATH"))
        if not lake_exe:
            sys.exit("Baseline .lake/build/lib/lean/RoundedGeometry.olean missing and lake not found on PATH.")
        print("Building baseline RoundedGeometry library via lake...", flush=True)
        subprocess.run([lake_exe, "build", "RoundedGeometry"], cwd=lib, env=env, check=True)

    env["LEAN_PATH"] = str(out) + os.pathsep + str(lib / ".lake" / "build" / "lib" / "lean")
    env["LEAN_NUM_THREADS"] = "3"

    t = time.perf_counter()

    def note(*a: object) -> None:
        print(round(time.perf_counter() - t, 2), *a, flush=True)

    def run(argv: list[str], log_name: str | None = None) -> str:
        r = subprocess.run(
            argv,
            cwd=base,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
            errors="replace",
        )
        if log_name:
            (logdir / (log_name + ".log")).write_text(r.stdout, encoding="utf-8", newline="\n")
        check(
            r.returncode == 0 and "warning:" not in r.stdout and "error:" not in r.stdout,
            f"{argv} exit={r.returncode}\n{r.stdout[-3500:]}",
        )
        return r.stdout

    ver = run([lean_exe, "--version"]).strip()
    check("version 4.37.0," in ver, ver)
    note(ver, "baseline manifest", base_count)
    note(fee_check)

    seen: set[str] = set()
    decls: list[tuple[str, str, str]] = []

    def visit(name: str) -> None:
        if name in seen or name in info["modules"]:
            return
        seen.add(name)
        src = Path(name + ".lean")
        body = src.read_text(encoding="utf-8-sig")
        check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", body), name)
        for dep in re.findall(r"^import\s+(\S+)", body, re.M):
            visit(dep)
        run([lean_exe, "-o", str(out / (name + ".olean")), str(src)])
        note("built", name)
        space: list[str] = []
        for line in body.splitlines():
            if line.startswith("namespace "):
                space.append(line.split()[1])
            if line.startswith("end "):
                check(space.pop() == line.split()[1], line)
            m = re.match(r"^(?:@\[.*?\] )?(theorem|def|abbrev|structure|inductive) ([^\s({:]+)", line)
            if m:
                decls.append((name, m[1], ".".join(space + [m[2]])))

    visit("ReviewProofs")
    checks_set = {
        "ReviewChecks",
        "SliceChecks",
        "PhaseChecks",
        "TuringChecks",
        "SpaceChecks",
        "RailChecks",
        "NodeChecks",
        "GeneratorChecks",
        "WriterChecks",
        "ResultAudit",
    }
    unlisted = {p.stem for p in base.glob("*.lean")} - seen - checks_set - {"ExtensionIndex", "PaperIndex"}
    check(not unlisted, "unlisted modules: " + str(unlisted))
    check(len(decls) == len({x[2] for x in decls}) and len(decls) > 150, "incomplete declaration audit")

    audit = "import ReviewProofs\n"
    prev = None
    for n, kind, d in decls:
        if n != prev:
            audit += "\n-- " + n + "\n"
        prev = n
        audit += "#check " + d + "\n#print axioms " + d + "\n"
    index = base / "ExtensionIndex.lean"
    if args.write_index:
        index.write_text(audit, encoding="utf-8", newline="\n")
    check(index.read_text(encoding="utf-8") == audit, "extension index mismatch")

    data = run([lean_exe, "ExtensionIndex.lean"], "ExtensionIndex")
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", data)
    check(sorted(x for x, _ in reports) == sorted(x[2] for x in decls), "missing reports")
    used = {a for _, ax in reports for a in ax.replace(",", " ").split()}
    check(used <= verify.ALLOW, str(used))
    note(
        "audit",
        len(decls),
        "named declarations,",
        sum(kind == "theorem" for _, kind, _ in decls),
        "theorems,",
        len(seen),
        "modules including root,",
        sorted(used),
    )

    guide = run([lean_exe, "ResultAudit.lean"], "ResultAudit")
    key = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", guide)
    check(len(key) == 48 and len({k for k, _ in key}) == 48, "incorrect focused audit")
    check(set(key) <= set(reports), "differences in focused audit")
    check(
        {
            "Uniform.TM.total_pspace",
            "Uniform.TM.counting_class",
            "Uniform.TM.phase_dag",
            "Uniform.TM.two_pillars_total",
            "Uniform.TM.theorem_3_2",
            "Uniform.TM.stopping_counting",
            "Uniform.TM.stopping_pspace",
            "Uniform.TM.phase_writer",
            "Uniform.Writer.Interpreter.produce_ok",
            "Uniform.TM.phase_verify",
        }
        <= {k for k, _ in key},
        "missing principal result",
    )
    note("focused audit PASS", len(key))

    note("checks", run([lean_exe, "ReviewChecks.lean"], "ReviewChecks"))
    demo = run([lean_exe, "SliceChecks.lean"], "SliceChecks")
    for expected in (
        "some (2147483648, 512, (1, false), 1, false)",
        "some (2147483648, 1527, (1, true), 1, true)",
    ):
        check(expected in demo, "lost regression " + expected)
    note("SliceChecks PASS", demo[-240:])

    demo = run([lean_exe, "PhaseChecks.lean"], "PhaseChecks")
    check(
        "(true, true, true, true)" in demo
        and demo.count("some ((1, true), 2,") == 2
        and "slices := 2, runs := 2, levels := 0, nodes := 2" in demo,
        "phase checks failed",
    )
    note("PhaseChecks PASS", demo[-280:])

    demo = run([lean_exe, "TuringChecks.lean"], "TuringChecks")
    check("(true, true, true, true, true, true)" in demo and "Uniform.TM.gap_barrier" in demo, "Turing checks failed")
    note("TuringChecks PASS", demo[:110])

    demo = run([lean_exe, "SpaceChecks.lean"], "SpaceChecks")
    check(
        demo.splitlines()[0] == "(true, true, true, true, true, true, true, true)"
        and "Uniform.TM.total_pspace" in demo
        and "sorryAx" not in demo,
        "PSPACE checks failed",
    )
    note("SpaceChecks PASS", demo[:108])

    demo = run([lean_exe, "RailChecks.lean"], "RailChecks")
    check(
        demo.splitlines()[:2]
        == ["(true, true, true, true, true, true, true)", "(2147483648, 3, 2, 470400, 512)"]
        and "Uniform.TM.theorem_3_2" in demo
        and "Uniform.TM.phase_fixed" in demo
        and "sorryAx" not in demo,
        "phase machine checks failed",
    )
    note("RailChecks PASS", demo[:106])

    demo = run([lean_exe, "NodeChecks.lean"], "NodeChecks")
    for sample in (
        "some (true, 0, 1, 231, 0, (1, true), 0, false)",
        "some (true, 0, 1, 393, 0, (1, true), 2, false)",
        "some (true, 2147483648, 512, 493056, 31, (1, false), 1, false)",
        "some (true, 2147483648, 1527, 1598769, 93, (1, true), 1, true)",
    ):
        check(sample in demo, "DAG checks failed: " + sample)
    check("Uniform.TM.phase_dag" in demo and "sorryAx" not in demo and "some (false," not in demo, "DAG audit failed")
    note("NodeChecks PASS", demo[-482:])

    demo = run([lean_exe, "GeneratorChecks.lean"], "GeneratorChecks")
    check(
        demo.splitlines()[:2] == ["(true, true, true, true, true, true)", "(2047, 8, 0)"]
        and "Uniform.TM.counting_class" in demo
        and "Uniform.TM.two_pillars_total" in demo
        and "Uniform.TM.full_signed_iff" in demo
        and "sorryAx" not in demo,
        "total generator checks failed",
    )
    note("GeneratorChecks PASS", demo[:124])

    demo = run([lean_exe, "WriterChecks.lean"], "WriterChecks")
    expected_lines = [
        "(true, true, true, true, true, true)",
        "(true, 0, 1, 231, 252, some (1, true), some (0, false))",
        "(true, 2147483648, 512, 493056, 493077, some (1, false), some (1, false))",
        "(true, 2147483648, 1527, 1598769, 1598790, some (1, true), some (1, true))",
    ]
    check(
        demo.splitlines()[:4] == expected_lines
        and "Uniform.TM.phase_writer" in demo
        and "Uniform.Writer.Interpreter.produce_ok" in demo
        and "Uniform.TM.phase_verify" in demo
        and "sorryAx" not in demo,
        "writer regression failure: " + demo[:430],
    )
    note("WriterChecks PASS", demo[:284])

    prefix_proc = subprocess.run(
        [lean_exe, "--print-prefix"],
        cwd=base,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        encoding="utf-8",
        errors="replace",
    )
    tool_dirs: list[str] = []
    if prefix_proc.returncode == 0 and prefix_proc.stdout.strip():
        tc_bin = Path(prefix_proc.stdout.strip()) / "bin"
        if tc_bin.is_dir():
            tool_dirs.append(str(tc_bin))
    tool_dirs.append(str(Path(lean_exe).resolve().parent))
    if env.get("PATH"):
        tool_dirs.append(env["PATH"])
    tool_search_path = os.pathsep.join(tool_dirs)

    def replay(tool: str) -> None:
        exe = shutil.which(tool, path=tool_search_path)
        check(exe is not None, f"{tool} not found via lean --print-prefix or PATH")
        argv = [exe, "-v", "--fresh", "ReviewProofs"]
        note("starting", tool, "-v", "--fresh", "ReviewProofs")
        result = run(argv, tool)
        check("replaying ReviewProofs with --fresh" in result, tool)
        note("PASS", tool, "--fresh", "exit 0")

    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(replay, ["leanchecker", "leanchecker-paranoid"]))

    check(verify.check_sums(lib) > 0, "baseline changed")
    check(check_ext_sums(base) == ext_count, "extension changed during verification")
    note("PASS all")


if __name__ == "__main__":
    main()
