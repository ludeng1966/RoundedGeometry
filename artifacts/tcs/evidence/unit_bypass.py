"""Independent 3D geometric regression and Lean cross-check for Theorem 7.5.

Tests the modified three-word unit-supremum bypass construction (Section 7.4 and
Appendix B): relocated probes at anchor rank P/2 - 1, clipped domain box, two
extended root bands, and the vertical left-wall bypass channel. Verifies:
1. Both relocated probes remain inside E_0(1) across all tested instances.
2. Below threshold (r < 1), the three-word bypass connects the probes on every
   instance; deleting the vertical channel word kills that sub-threshold bypass.
3. At threshold (r = 1), exact upper/lower eroded-connectivity sandwich bounds
   coincide and match QBF truth (producing [0, 1] for true and [0, 1) for false).
4. With --lean, builds a temporary Lean 4.37.0 harness over an isolated copy of
   evidence/unified (without modifying the pinned tree) and verifies exact
   agreement on box bounds, relocated probes, all W+3 guard words, and truth
   values across all 75 normalized benchmark formulas.
"""
from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
from itertools import product
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from eight import canonical, normalize, truth

if not __debug__:
    sys.exit("Checks require assertions. Disable Python optimization.")


def build_unit_bypass_spec(q: str, cnf: list[tuple[int, ...]], kill_shaft: bool = False):
    """Construct exact unscaled integer ticks and scaled rational data for Theorem 7.5."""
    assert q[0] == "E" and len(cnf) >= 2 and len(cnf) % 2 == 0
    padded = [tuple(c) + (c[0],) * (3 - len(c)) for c in cnf]
    n = len(q)
    m = len(padded)
    P = 16 * (8 ** n)
    K = P // 2
    H = 16 * (n + 2)
    J = H + 8 * m + 40
    U = 2 * J + 8
    f = P.bit_length() - 1 + (U + 1).bit_length() + 16
    M = 1 << f
    L = -2 * P * M + P
    g = L + M
    D = lambda j: 16 * (8 ** j)
    A = lambda j: D(j) * (1 - 3 * M // 2)
    X = A(n) - M - P
    Z = lambda i: -7 * M // 2 + 4 * i + 2
    V = lambda d, b: M // 2 - d * M + int(b) * d // 2
    step = lambda x: 1 << ((-x).bit_length() - 1 - f)

    def rank(x: int) -> int:
        if x > 0:
            e = x.bit_length() - 1 - f
            s = 1 << e
            return (x - (s << f)) // s + (e + 1) * M
        s = step(x)
        return x // s - (s.bit_length() - 1) * M

    words: list[tuple[int, int, int, int]] = []

    def row(a: int, b: int, i: int, cuts=()):
        cur = a
        for u in sorted(set(cuts)):
            words.append((cur, u - step(u), Z(i), Z(i)))
            cur = u + step(u + 1)
        words.append((cur, b, Z(i), Z(i)))

    for j in range(n + 1):
        t = 8 * (n + 1 - j)
        bands = [(0, t), (H - t, H)] + ([(t + 8, H - t - 8)] if j and q[-j] == "A" else [])
        for a, b in bands:
            words.append((A(j), A(j), Z(a), Z(b)))
        if j:
            specs = [(0, None), (H, None)] if q[-j] == "E" else [(0, 1), (t + 8, 0), (H - t - 8, 1), (H, 0)]
            for i, b in specs:
                cuts = [V(D(j) // 4, 0)] + ([] if b is None else [V(D(j), b)])
                row(A(j), A(j - 1), i, cuts)

    F = (-2 * P * M, -7 * P * M // 4)
    N = (A(0), -20 * M)
    for c, clause in enumerate(padded):
        a = -8 * (c + 1)
        for i, x in enumerate(clause):
            row(F[0], N[1], a - 2 * i, [V(D(abs(x)), x > 0)])
        row(F[0], N[1], a - 6, [V(P // 4, 1)])
        for i in (1, 3, 5):
            for pair in (F, N):
                row(*pair, a - i)
        if c + 1 < m:
            row(*(F if c % 2 == 0 else N), a - 7)

    for i in range(-7, 1):
        row(*N, i)
    for i in range(-8 * m - 5, H):
        row(-8 * M, -7 * M, i)
    for i in (-8 * m - 6, H):
        row(A(0), -7 * M, i)

    # Three added words: low extended band, high extended band, vertical bypass shaft
    words.append((g, A(n), Z(0), Z(8)))
    words.append((g, A(n), Z(H - 8), Z(H)))
    if not kill_shaft:
        words.append((g, g, Z(0), Z(H)))

    return {
        "n": n,
        "m": m,
        "P": P,
        "K": K,
        "H": H,
        "f": f,
        "M": M,
        "L": L,
        "g": g,
        "X": X,
        "words": words,
        "step": step,
        "rank": rank,
    }


def scan_unit_bypass(raw_q: str, raw_cnf, expected_truth: bool, kill_shaft: bool = False):
    q, cnf = normalize(raw_q, raw_cnf)
    assert truth(q, cnf) == expected_truth
    spec = build_unit_bypass_spec(q, cnf, kill_shaft=kill_shaft)
    K, H, M, L, X = spec["K"], spec["H"], spec["M"], spec["L"], spec["X"]
    words, step, rank = spec["words"], spec["step"], spec["rank"]

    def inv(a: int, b: int, y: int) -> tuple[int, int]:
        lo = a - step(a) // 2 + (rank(a) & 1) - y
        hi = b + step(b + 1) // 2 - (rank(b) & 1) - y
        return rank(lo) + int(lo % step(lo) != 0), rank(hi)

    l_rk = rank(L)
    r_max_rk = rank(-6 * M)

    def build_slice(k: int):
        d = defaultdict(list)
        y = M + k
        for a, b, c, e in words:
            u, v = inv(c, e, y)
            if u > v:
                continue
            l, r = inv(a, b, y)
            l = max(l, l_rk)
            r = min(r, r_max_rk)
            if l <= r:
                for z in range(u, v + 1):
                    d[z].append((l, r))
        for z, segs in d.items():
            merged = []
            for l, r in sorted(segs):
                if merged and merged[-1][1] + 1 >= l:
                    merged[-1] = (merged[-1][0], max(merged[-1][1], r))
                else:
                    merged.append((l, r))
            d[z] = merged
        return d

    x_rk = rank(X)
    z_rks = [rank(-9 * M // 2 + 4 * i - K) for i in (3, H - 3)]
    slices = [build_slice(k) for k in range(K - 2, 3 * K)]

    # Probe safety across [K-2, K+2] (covers full closed unit cube at relocated probes)
    assert all(
        any(l <= x_rk <= r for l, r in s[z]) for s in slices[:5] for z in z_rks
    ), (q, cnf, "probe unsafe at threshold")

    # Sub-threshold bypass on slice K-1 (index 1 in slices)
    bypass_ok = all(
        any(l == l_rk and r >= x_rk for l, r in slices[1][z]) for z in z_rks
    ) and all(
        any(l == l_rk for l, r in slices[1].get(z, []))
        for z in range(z_rks[0], z_rks[1] + 1)
    )
    assert bypass_ok != kill_shaft, (q, cnf, bypass_ok, kill_shaft)

    def connected(upper: bool) -> tuple[bool, int]:
        par: list[int] = []
        last: dict[int, list[tuple[int, int, int]]] = {}
        pins: list[int] = []

        def find(i: int) -> int:
            while par[i] != i:
                par[i] = par[par[i]]
                i = par[i]
            return i

        for j in range(2, len(slices)):
            cur = defaultdict(list)
            for z, segs in sorted(slices[j].items()):
                if not upper and (j % 2 == 1):
                    for h in (j - 1, j + 1):
                        nbr = slices[h].get(z, []) if h < len(slices) else []
                        segs = [
                            (max(l, a), min(r, b))
                            for l, r in segs
                            for a, b in nbr
                            if max(l, a) <= min(r, b)
                        ]
                for l, r in segs:
                    idx = len(par)
                    par.append(idx)
                    if j == 4 and z in z_rks and l <= x_rk <= r:
                        pins.append(idx)
                    nbr_keys = [(cur, z - 1), (last, z)] + (
                        [(last, z - 1), (last, z + 1)] if upper else []
                    )
                    for bucket, tz in nbr_keys:
                        for a, b, o in bucket.get(tz, []):
                            if max(a, l) <= min(r, b) + int(upper):
                                par[find(o)] = find(idx)
                    cur[z].append((l, r, idx))
            last = cur
        assert len(pins) == 2
        return find(pins[0]) == find(pins[1]), len(par)

    lo_conn, lo_nodes = connected(False)
    hi_conn, hi_nodes = connected(True)
    assert lo_conn == hi_conn == expected_truth, (q, cnf, lo_conn, hi_conn, expected_truth)
    return len(slices), lo_nodes, hi_nodes


LEAN_DUMP_CLIENT = """import RoundedGuards
import RankReduction
import Evaluation
import Unified.PromiseModel
open Wiring Wiring.Frame Unified.Rails.Endpoint

def parseFormula (line : String) : Option Formula := do
  let q::xs := line.splitOn " " | none
  let Q := q.toList.toArray
  guard (Q.all fun c => c == 'E' || c == 'A')
  let rows := (← xs.mapM String.toInt?).toArray
  let n := Q.size
  let m := rows.size/3
  guard (rows.size == 3*m)
  guard (rows.all fun x => 1 ≤ x.natAbs && x.natAbs ≤ n)
  let uni := fun j => Q[n-1-j]? == some 'A'
  let atLit := fun c i => rows[3*c+i]?.getD 1
  if a : 0 < n then
    if h : 2 ≤ m then
      if b : m%2 = 0 then
        if g : uni (n-1) = false then
          return ⟨n,m,a,h,b,uni,g,fun c i => ((atLit c i).natAbs-1)%n,
            fun c i => decide (0 < atLit c i),fun _ _ _ _ => Nat.mod_lt _ a⟩
        else none
      else none
    else none
  else none

def showWord (w : Word) : String :=
  s!"{w.horiz.lo} {w.horiz.hi} {w.vert.lo} {w.vert.hi}"

def showRat (r : Rat) : String := s!"{r.num}/{r.den}"
def showVec3 (v : RN.VecD Rat 3) : String :=
  s!"{showRat (v 0)} {showRat (v 1)} {showRat (v 2)}"

def dumpOne (f : Formula) : IO Unit := do
  let inst := instance3 f
  let ws := table f
  IO.println s!"{prec f} {shiftBy f} {showVec3 inst.lo} {showVec3 inst.hi} {showVec3 (fixed f false)} {showVec3 (fixed f true)} {ws.length} {if evaluate f then 1 else 0}"
  for w in ws do
    IO.println (showWord w)

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  for row in (← IO.FS.lines path) do
    match parseFormula row.trimAscii.toString with
    | some f => dumpOne f
    | none => return 1
  return 0
"""


def run_lean_comparison(here: Path) -> None:
    lake = shutil.which("lake")
    if not lake:
        sys.exit("Put Lean 4.37.0 and Lake on PATH for --lean.")
    unified = here.parents[2]
    env = dict(os.environ)
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH", "PYTHONOPTIMIZE"):
        env.pop(k, None)
    subprocess.run(
        [sys.executable, "-B", "-X", "utf8", str(unified / "verify.py"), "--integrity"],
        cwd=unified,
        env=env,
        check=True,
    )
    records = json.loads((here / "eight_row.json").read_text(encoding="utf-8"))
    cases, lines = [], []
    for prefix, clauses, q_norm, expected, _ in records:
        q, rows = normalize(prefix, clauses)
        assert q == q_norm and truth(q, rows) == expected
        padded = [tuple(c) + (c[0],) * (3 - len(c)) for c in rows]
        cases.append((q, padded, expected))
        lines.append(" ".join([q] + [str(x) for c in padded for x in c]))
    assert len(cases) == 75

    with tempfile.TemporaryDirectory(prefix="unit-bypass-") as tmp:
        root = Path(tmp)
        for row in (unified / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
            sig, rel = row.split("  ", 1)
            dest = root / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(unified / rel, dest)
            assert hashlib.sha256(dest.read_bytes()).hexdigest() == sig
        (root / "DumpUnitBypass.lean").write_text(LEAN_DUMP_CLIENT, encoding="utf-8", newline="\n")
        with (root / "lakefile.lean").open("a", encoding="utf-8", newline="\n") as lf:
            lf.write("\nlean_exe dump_unit_bypass where\n  root := `DumpUnitBypass\n")
        subprocess.run([lake, "build", "dump_unit_bypass"], cwd=root, env=env, check=True)
        exe = root / ".lake/build/bin/dump_unit_bypass"
        if sys.platform == "win32":
            exe = exe.with_suffix(".exe")
        in_file = root / "prefixes.txt"
        in_file.write_text("\n".join(lines) + "\n", encoding="ascii")
        out_lines = subprocess.run(
            [str(exe), str(in_file)], cwd=root, env=env, check=True, stdout=subprocess.PIPE, text=True
        ).stdout.splitlines()

    it = iter(out_lines)
    total_words = 0
    for ix, (q, padded, expected) in enumerate(cases):
        hdr = next(it).split()
        assert len(hdr) == 16, (ix, hdr)
        f_prec = int(hdr[0])
        shift_by = int(hdr[1])
        lo_rat = [Fraction(s) for s in hdr[2:5]]
        hi_rat = [Fraction(s) for s in hdr[5:8]]
        p0_rat = [Fraction(s) for s in hdr[8:11]]
        p1_rat = [Fraction(s) for s in hdr[11:14]]
        w_cnt = int(hdr[14])
        ev_bit = int(hdr[15])

        spec = build_unit_bypass_spec(q, padded, kill_shaft=False)
        f, P, K, H, M, L, X = (
            spec["f"],
            spec["P"],
            spec["K"],
            spec["H"],
            spec["M"],
            spec["L"],
            spec["X"],
        )
        rank = spec["rank"]
        scale = Fraction(1 << (shift_by - f), 1)
        assert f_prec == f and shift_by == f + 1, (ix, f_prec, shift_by, f)
        assert ev_bit == int(expected), (ix, ev_bit, expected)

        # Scaled unit=2^(t-f)=2: value(anchorRank(k)) = 2*(M + k), value(x) = 2*x
        exp_pin_y = Fraction(M + (K - 1)) * scale
        exp_lo = [
            exp_pin_y - 1,
            Fraction(L) * scale,
            Fraction(-19 * M // 4) * scale,
        ]
        exp_hi = [
            Fraction(M + (3 * K - 1)) * scale,
            Fraction(-6 * M) * scale,
            Fraction(-17 * M // 4) * scale,
        ]
        exp_p0 = [exp_pin_y, Fraction(X) * scale, Fraction(-9 * M // 2 + 4 * 3 - K) * scale]
        exp_p1 = [exp_pin_y, Fraction(X) * scale, Fraction(-9 * M // 2 + 4 * (H - 3) - K) * scale]
        assert lo_rat == exp_lo, (ix, lo_rat, exp_lo)
        assert hi_rat == exp_hi, (ix, hi_rat, exp_hi)
        assert p0_rat == exp_p0, (ix, p0_rat, exp_p0)
        assert p1_rat == exp_p1, (ix, p1_rat, exp_p1)

        actual_words = Counter(tuple(map(int, next(it).split())) for _ in range(w_cnt))
        wanted_words = Counter(tuple(map(rank, w)) for w in spec["words"])
        assert actual_words == wanted_words, (ix, actual_words - wanted_words, wanted_words - actual_words)
        total_words += w_cnt

    assert next(it, None) is None
    print(
        f"PASS Lean/Python Theorem 7.5 unit-bypass agreement: {len(cases)} formulas, "
        f"{total_words} words ({4 * total_words} endpoint ranks), box bounds & relocated probes exact"
    )


def main():
    here = Path(__file__).resolve().parent
    if "--lean" in sys.argv:
        run_lean_comparison(here)
        return

    xor = [(1, 2), (-1, -2)]
    quick_cases = [
        ("EA", xor, False),
        ("AE", xor, True),
        ("EE", xor, True),
        ("EAE", [(3, -2), (2, -1), (-3, 1)], False),
    ]
    if "--quick" in sys.argv:
        cases = quick_cases
    else:
        cases = []
        for i, j in product([1, -1], repeat=2):
            cases.append(("E", [(i,), (j,)], i == j))
        for q in ("EA", "EE"):
            for mask in range(16):
                cnf = list(canonical(2, mask))
                cases.append((q, cnf, truth(q, cnf)))
        cases.extend(quick_cases)
        cases.append(("EAE", [(3, 2, 1), (3, -2, -1)], True))

    total_slices = total_lo = total_hi = 0
    for q, cnf, expected in cases:
        s_cnt, lo_n, hi_n = scan_unit_bypass(q, cnf, expected, kill_shaft=False)
        total_slices += s_cnt
        total_lo += lo_n
        total_hi += hi_n

    # Negative control: omitting the vertical shaft kills the sub-threshold bypass
    scan_unit_bypass("EA", xor, False, kill_shaft=True)
    true_cnt = sum(1 for _, _, b in cases if b)
    print(
        f"PASS Theorem 7.5 unit-bypass 3D sandwich scan: {len(cases)} runs "
        f"({true_cnt} true -> [0,1], {len(cases) - true_cnt} false -> [0,1)), "
        f"{total_slices} anchor slices, {total_lo}/{total_hi} lower/upper segment nodes, "
        f"probe safety & shaft-deletion control verified"
    )


if __name__ == "__main__":
    main()
