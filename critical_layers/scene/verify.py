"""Rebuild the local comparison module in the dependency's ignored build directory."""
import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys

if not __debug__:
    sys.exit("Checks require assertions. Disable Python optimization.")

ALLOW = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_LINE_RE = re.compile(
    r"^'([^']+)' (?:depends on axioms:\s*\[([A-Za-z0-9_.]+(?:, [A-Za-z0-9_.]+)*)\]|does not depend on any axioms)\s*$"
)


def parse_and_check_axioms(text: str, expected_names: list[str]) -> None:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    found_names: list[str] = []
    for ln in lines:
        m = AXIOM_LINE_RE.match(ln)
        if not m:
            raise ValueError(f"Unrecognized audit output line: {ln!r}")
        name, raw_deps = m.group(1), m.group(2)
        dep_list = raw_deps.split(", ") if raw_deps is not None else []
        if len(dep_list) != len(set(dep_list)):
            raise ValueError(f"Duplicate axioms in {name}: {dep_list}")
        deps = set(dep_list)
        illegal = deps - ALLOW
        if illegal:
            raise ValueError(f"Disallowed axioms for {name}: {sorted(illegal)}")
        found_names.append(name)
    if found_names != expected_names:
        raise ValueError(f"Declaration list mismatch: got {found_names}, expected {expected_names}")


def self_test_axiom_gate(expected_names: list[str]) -> None:
    good = "\n".join(
        f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for n in expected_names
    )
    parse_and_check_axioms(good, expected_names)
    bad_cases = [
        "\n".join(f"'{n}' depends on axioms: [UnexpectedAssumption]" for n in expected_names),
        f"'{expected_names[0]}' depends on axioms: [propext]",
        good + f"\n'{expected_names[0]}' depends on axioms: [propext]",
        " ".join(expected_names),
    ] + [
        good.replace("[propext, Classical.choice, Quot.sound]", bad_list)
        for bad_list in ("[]", "[, ,]", "[propext Quot.sound]", "[propext,,Quot.sound]", "[propext, propext]")
    ]
    for bad in bad_cases:
        try:
            parse_and_check_axioms(bad, expected_names)
        except ValueError:
            continue
        sys.exit(f"Axiom gate self-test failed to reject: {bad!r}")


here = Path(__file__).resolve().parent
cwd = here.parent / "CriticalLayers"
build = Path(".lake/build/lib/lean")
expected_decls = re.findall(
    r"^#print axioms (\S+)", (here / "Audit.lean").read_text(encoding="utf-8"), re.M
)
if not expected_decls or len(expected_decls) != len(set(expected_decls)):
    sys.exit("Invalid declaration list in Audit.lean.")
self_test_axiom_gate(expected_decls)

if not shutil.which("lake"):
    sys.exit("Put Lean 4.37.0's bin directory on PATH.")


def run(*args, capture=False):
    print("+ lake", *args, flush=True)
    proc = subprocess.run(
        ["lake", *map(str, args)],
        cwd=cwd,
        check=True,
        stdout=subprocess.PIPE if capture else None,
    )
    if capture:
        text = proc.stdout.decode("utf8")
        print(text, flush=True)
        return text


run("build", "CriticalLayers", "RN32Proof.MixedBounds", "RN32Proof.VoxelBinning")
for name in ["SceneCheck.lean", "Audit.lean"]:
    print(hashlib.sha256((here / name).read_bytes()).hexdigest(), name)
    dest = cwd / build / ("SceneCheckAudit.lean" if name.startswith("Audit") else name)
    shutil.copyfile(here / name, dest)
run("env", "lean", "-R", build, "-o", build / "SceneCheck.olean", build / "SceneCheck.lean")
a = run("env", "lean", build / "SceneCheckAudit.lean", capture=True)
try:
    parse_and_check_axioms(a, expected_decls)
except ValueError as exc:
    sys.exit(f"Unexpected audit output: {exc}")

client = here / "Replay.lean"
print(hashlib.sha256(client.read_bytes()).hexdigest(), client.name)
shutil.copyfile(client, cwd / build / "SceneCheckReplay.lean")
lines = run("env", "lean", build / "SceneCheckReplay.lean", capture=True).splitlines()
want = [
    "C2 %d %s %d" % (i, "0" * i + "1" + "0" * (7 - i), i ^ 4) for i in range(8)
] + ["C2 controls PASS"]
if lines != want:
    sys.exit("Report comparison replay differs from Table C1 or Figure C1.")
for tool in ["leanchecker", "leanchecker-paranoid"]:
    run("env", tool, "-v", "--fresh", "SceneCheck")
print("PASS SceneCheck")
