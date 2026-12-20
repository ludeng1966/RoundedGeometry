"""Run independently with python -B tests/check.py records/fixtures.tsv rerun/tests."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json
import sys
from grid import grid, incidence
from hierarchy import all_tables
from mathematics import line_tests, packing, permutation_trials, motion_trial
from negative import boundary, mutants
from physical import (A, M, Y, CX, CY, AXES, PLUS, MINUS, LOW, HIGH, XANY, YANY,
                      ODD, EVEN, ROOF, rank, decode, passes, raw, mid, fixtures)

RADII = tuple(map(F,"0 1 7/4 511/256 2 513/256 9/4 639/256 5/2 641/256 11/4 3 13/4".split()))
TRACKS = ("strict","closed","limit")


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False, sort_keys=True)+"\n",
                    encoding="utf8", newline="\n")


def scalar_tests():
    traces, cells = {}, {}
    for axis in AXES:
        cells[axis] = [dict(local=list(map(str,span)), input_rank=i, output_rank=j)
                       for span, i, j in raw(axis)]
    n = 0
    for alpha in (-3,0,3):
        a = decode(rank(A+alpha))
        assert a == A
        for k in range(49):
            t = F(k,4)
            i = rank(Y-3+t)
            j = rank(a+decode(i))
            assert passes(j,PLUS)==(t<=5) and passes(j,MINUS)==(0<t<=5) and passes(j,YANY)
            assert passes(j,ROOF) == (t < 9)
            if t in (0,F(1,4),2,5,F(21,4),F(35,4),9,12):
                traces[str(t)] = dict(input_rank=i, input=str(decode(i)), exact_sum=str(a+decode(i)),
                    output_rank=j, output=str(decode(j)), closed=passes(j,PLUS), lower_open=passes(j,MINUS), upper_open=passes(j,ROOF))
            n += 1
        for k in range(-32,113):
            t = F(k,4)
            j = rank(a+decode(rank(M+t)))
            assert passes(j,LOW) == (t<6) and passes(j,HIGH) == (t>10) and passes(j,XANY)
            assert passes(j,EVEN) == (-2<=t<=2) and passes(j,ODD) == (18<t<22)
            n += 1
    assert decode(rank(CY-2)) == CY
    assert all(decode(rank(M+t))==M+8 for t in (6,10))
    return {"input_atoms":cells,"quarter_grid":n,"vertical":traces}


def controls():
    # With both intermediate faces removed, the included corner alone must join the two opens.
    a={(1,1):(1,), (2,2):(1,), (3,3):(1,)}
    marks=[((1,1),(0,)),((3,3),(0,))]
    assert incidence(a,marks)[0]==(0,0)
    del a[(2,2)]
    assert incidence(a,marks)[0]==(0,1)
    # Two closures touch, but the mixed directions have no actual incident point.
    b={(1,0):(1,), (0,1):(1,)}
    assert incidence(b,[((1,0),(0,)),((0,1),(0,))])[0]==(0,1)


def main(fixture_path, target):
    if not __debug__:
        raise RuntimeError("Assertions must stay enabled")
    out = Path(target)
    out.mkdir(exist_ok=True, parents=True)
    cases, specs, packed, report = fixtures(fixture_path)
    controls()
    report["line"] = line_tests()
    report["permutation"] = permutation_trials()
    report["bell"] = packing(packed)
    hier = all_tables()
    save(out/"hierarchy.json",hier)
    for k in ("complete_chains","matrices","off_diagonal_reads"):
        report[k] = sum(z[k] for z in hier["cases"])
    scalar = scalar_tests()
    report["scalar_cases"] = scalar["quarter_grid"]
    report["input_cells"] = {k:len(x) for k,x in scalar["input_atoms"].items()}
    save(out/"scalar.json", scalar)
    faults = mutants(cases,specs)
    report["faults"] = [row["id"] for row in faults]
    save(out/"counterexamples.json", {"controlled_faults":faults, "equalities":boundary(cases,specs)})
    print("PASS exact ranks, physical programs, A-R1 to A-R4, side conditions and mutants",flush=True)
    rows = []
    stats, summary = Counter(), {}
    for name, case in specs.items():
        words = cases[name]["words"]
        for r in RADII:
            batch = {}
            for track in TRACKS:
                rec = grid(case,r,words,expand=not case.inside,track=track)
                rec.update(name=name,track=track)
                rows.append(rec)
                batch[track] = rec
                stats["track_runs"] += 1
                for k in ("centre_cells","horizontal_cells","truth_patterns","safe_cells","blocks",
                          "contacts","higher_codimension_contacts","expanded_blocks","expanded_corners","folded_products"):
                    stats[k] += rec.get(k,0)
                if rec.get("empty_anchor"):
                    stats["empty_anchor"] += 1
                if "expanded_blocks" in rec:
                    stats["expanded_runs"] += 1
            if r == case.rho:
                abc = [batch[t]["components"] for t in TRACKS]
                summary[name] = dict(counts=abc, stations=batch["closed"]["labels"])
                if name.startswith(("six-","nine-")):
                    assert abc == [4,2,1]
                if case.flags:
                    assert abc == [6,2,1]
                    q0, q1 = batch["closed"]["queries"]
                    mask = int(name.split("-")[1])
                    assert q0 is not None and q1 is not None and (q0 == q1) == bool(mask & 4)
                if name.startswith("five-"):
                    assert abc == [3,2,1]
            if case.flags and r == 3:
                mask = int(name.split("-")[1])
                st = summary[name]
                st["at_three"] = batch["closed"]["queries"]
                assert [v is not None for v in st["at_three"]] == [bool(mask & 1),bool(mask & 2)]
                assert [batch[t]["components"] for t in TRACKS] == [0,6,6]
            if not case.flags and r in (0,case.rho,3,case.rho-F(1,256),case.rho+F(1,256)):
                stats["motion_checks"] += motion_trial(case,words,r)
        if name.startswith(("five-","six-","nine-")):
            v = summary[name]["stations"]
            j = 2 if name.startswith("five-") else 1
            assert (v[0]==v[j]) == name.endswith("together")
        if len(rows)%(len(RADII)*len(TRACKS)*10) == 0:
            print(f"  {len(rows)} track/radius/program combinations checked", flush=True)
    assert stats["track_runs"] == len(specs)*len(RADII)*len(TRACKS)
    report.update(stats)
    report.update(radii=list(map(str,RADII)), tracks=list(TRACKS), critical=summary,
                  corner_controls=3, status="PASS")
    (out/"grid.jsonl").write_text("".join(json.dumps(row,sort_keys=True)+"\n" for row in rows),
                                    encoding="utf8", newline="\n")
    save(out/"summary.json", report)
    print("PASS exact product cells, chamber contacts, all station pairs and all components")
    print("PASS "+json.dumps(dict(stats),sort_keys=True))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
