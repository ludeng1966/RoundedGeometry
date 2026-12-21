"""Deterministic arithmetic verifier for the Waymo two-scan supplement study.

Verifies from evidence/waymo/{queries.csv, period_waymo_all.csv, period_waymo_high.csv, record.json}:
1. Query counts (2,059 in Set A; 845 in Set B) and |b_i - a_i| < m_i * H invariance.
2. Exact Table S18/S19 parameters, missing cross-section disjointness at V_* = 18,359,579 ticks
   for Set A (s_A = 6,782,660,245 ticks), and initial-pin optimality for Set B (s_B = 6,826,759,550 ticks).
3. Closed-square diagonal sample failure counts across (u, v) = (j, j) mm, j = 0..125 (58 in A, 84 in B).
4. Complete 32-period box containment and segment-by-segment verification of the 14-leg periodic walk
   for Set A (open square at s_A, certifying [0, rho_A)) and the 8-leg periodic walk for Set B
   (closed square at s_B, certifying [0, rho_B]).
"""
from __future__ import annotations

import csv
from fractions import Fraction
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "waymo"
H = 1 << 29          # 2^29 ticks per binary32 rank (h = 2^-9 m, tau = 2^-38 m)
P = 1 << 30          # 2^30 ticks per two-rank parity period (1/256 m)
TAU = Fraction(1, 1 << 38)
S_A = 6_782_660_245
S_B = 6_826_759_550
V_STAR = 18_359_579

EXPECTED_TABLE_ROWS = {
    (44264, 44144): (948_821_064, 14_405_381_200, 50),
    (61823, 61642): (924_962_124, -12_294_616_710, 50),
    (37692, 37516): (619_164_619, 13_842_770_562, 50),
}

EXPECTED_TURNS_A = [
    (1_330_466, 6_828_726),
    (77_005_855, 18_359_579),
    (289_715_452, 92_700_264),
    (538_201_378, 543_699_638),
    (613_876_767, 555_230_491),
    (826_586_364, 629_571_176),
    (P, P),
]

EXPECTED_TURNS_B = [
    (245_616_147, 136_807_761),
    (701_584_286, 441_444_763),
    (782_478_867, 673_670_481),
    (P, P),
]


def round_even_int(z: int) -> int:
    """Exact roundEven(z / H) for integer tick coordinate z."""
    q, rem = divmod(z, H)
    two_rem = rem << 1
    if two_rem < H:
        return q
    if two_rem > H:
        return q + 1
    return q if (q & 1) == 0 else q + 1


def round_inward_upper(z: int) -> int:
    """Left-hand limit lim_{t -> z^-} roundEven(t / H) for integer tick z."""
    q, rem = divmod(z, H)
    return q if (rem << 1) <= H else q + 1


def round_inward_lower(z: int) -> int:
    """Right-hand limit lim_{t -> z^+} roundEven(t / H) for integer tick z."""
    q, rem = divmod(z, H)
    return q if (rem << 1) < H else q + 1


def round_outward_upper(z: int) -> int:
    """Right-hand limit lim_{t -> z^+} roundEven(t / H) for strict pin-slack check."""
    return round_inward_lower(z)


def round_outward_lower(z: int) -> int:
    """Left-hand limit lim_{t -> z^-} roundEven(t / H) for strict pin-slack check."""
    return round_inward_upper(z)


def round_even_frac(z_ticks: Fraction) -> int:
    """Exact roundEven(z_ticks / H) for rational tick coordinate z_ticks."""
    x = z_ticks / H
    q = x.numerator // x.denominator
    rem = x - q
    half = Fraction(1, 2)
    if rem < half:
        return q
    if rem > half:
        return q + 1
    return q if (q & 1) == 0 else q + 1


def load_walk_ticks(csv_path: Path) -> list[tuple[int, int]]:
    pts: list[tuple[int, int]] = []
    with csv_path.open("r", encoding="utf-8", newline="") as fh:
        for row in csv.DictReader(fh):
            u_t = Fraction(row["u_m"]) / TAU
            v_t = Fraction(row["v_m"]) / TAU
            assert u_t.denominator == 1 and v_t.denominator == 1, f"Non-integer tick vertex in {csv_path}"
            pts.append((int(u_t.numerator), int(v_t.numerator)))
    return pts


def turns_to_vertices(turns: list[tuple[int, int]]) -> list[tuple[int, int]]:
    verts = [(0, 0)]
    u, v = 0, 0
    for nu, nv in turns:
        assert nu != u and nv != v
        u = nu
        verts.append((u, v))
        v = nv
        verts.append((u, v))
    return verts


def main() -> None:
    record = json.loads((ROOT / "record.json").read_text(encoding="utf-8"))
    assert Fraction(record["waymo_all"]["r_m"]) == S_A * TAU
    assert Fraction(record["waymo_high"]["r_m"]) == S_B * TAU

    rows_a: list[tuple[int, int, int, int, int]] = []
    rows_b: list[tuple[int, int, int, int, int]] = []
    found_special: dict[tuple[int, int], tuple[int, int, int]] = {}

    with (ROOT / "queries.csv").open("r", encoding="utf-8", newline="") as fh:
        for row in csv.DictReader(fh):
            src = int(row["source"])
            dst = int(row["target"])
            in_b = int(row["in_B"])
            a = int(row["a_ticks"])
            b = int(row["b_ticks"])
            m = int(row["m"])
            assert 0 <= a < P
            # Scope invariant: common error e = f preserves the diagonal because |b - a| < m * H
            assert abs(b - a) < m * H, f"Common-error bound violated on {src}->{dst}"
            tup = (src, dst, a, b, m)
            rows_a.append(tup)
            if in_b == 1:
                rows_b.append(tup)
            if (src, dst) in EXPECTED_TABLE_ROWS:
                found_special[(src, dst)] = (a, b, m)

    assert len(rows_a) == 2059, f"Expected 2,059 queries in Set A, got {len(rows_a)}"
    assert len(rows_b) == 845, f"Expected 845 queries in Set B, got {len(rows_b)}"
    assert found_special == EXPECTED_TABLE_ROWS, f"Special rows mismatch: {found_special}"

    # 1. Verify missing cross-section at V_* = 18,359,579 in Set A
    a1, b1, m1 = EXPECTED_TABLE_ROWS[(44264, 44144)]
    a2, b2, m2 = EXPECTED_TABLE_ROWS[(61823, 61642)]
    assert m1 == 50 and m2 == 50
    assert (b1 + V_STAR + S_A) == 39 * H + (H >> 1)
    assert round_even_int(b1 + V_STAR + S_A) == 40
    u_lower = S_A - a1 - (10 * H + (H >> 1))
    assert u_lower == 196_694_605
    assert round_even_int(a1 + (u_lower - 1) - S_A) == -11  # 40 - (-11) = 51 > 50

    assert (b2 + V_STAR - S_A) == -36 * H + (H >> 1)
    assert round_even_int(b2 + V_STAR - S_A) == -36
    u_upper = (14 * H + (H >> 1)) - a2 - S_A
    assert u_upper == 77_005_855
    assert round_even_int(a2 + (u_upper + 1) + S_A) == 15   # 15 - (-36) = 51 > 50
    assert u_upper < u_lower

    # 2. Verify pin feasibility & positive slack at (0,0) (and (32P, 32P) by periodicity)
    for src, dst, a, b, m in rows_a:
        # Strict outward slack at s_A ensures positive clearance slack at both pins
        assert round_outward_upper(b + S_A) - round_outward_lower(a - S_A) <= m, f"Pin A slack failed: {src}"
        assert round_outward_upper(a + S_A) - round_outward_lower(b - S_A) <= m, f"Pin A slack failed: {src}"

    no_slack_b: list[int] = []
    for src, dst, a, b, m in rows_b:
        assert round_even_int(b + S_B) - round_even_int(a - S_B) <= m, f"Pin B failed: {src}"
        assert round_even_int(a + S_B) - round_even_int(b - S_B) <= m, f"Pin B failed: {src}"
        if (round_outward_upper(b + S_B) - round_outward_lower(a - S_B) > m or
                round_outward_upper(a + S_B) - round_outward_lower(b - S_B) > m):
            no_slack_b.append(src)
    assert no_slack_b == [37692], f"Expected unique tight pin query [37692] in B, got {no_slack_b}"
    a3, b3, m3 = EXPECTED_TABLE_ROWS[(37692, 37516)]
    assert b3 + S_B == 38 * H + (H >> 1) and round_even_int(b3 + S_B) == 38
    assert round_even_int(a3 - S_B) == -12 and 38 - (-12) == m3

    # 3. Verify 126 closed-square diagonal samples (u, v) = (j, j) mm, j = 0..125
    bad_diag_a = 0
    bad_diag_b = 0
    for j in range(126):
        c_ticks = Fraction(j, 1000) / TAU
        # Closed box [-1/8, 1/4]^2 check: [-32P, 64P]
        assert -32 * P <= c_ticks - S_B and c_ticks + S_B <= 64 * P
        fail_a = False
        for _, _, a, b, m in rows_a:
            if (round_even_frac(b + c_ticks + S_A) - round_even_frac(a + c_ticks - S_A) > m or
                    round_even_frac(a + c_ticks + S_A) - round_even_frac(b + c_ticks - S_A) > m):
                fail_a = True
                break
        if fail_a:
            bad_diag_a += 1

        fail_b = False
        for _, _, a, b, m in rows_b:
            if (round_even_frac(b + c_ticks + S_B) - round_even_frac(a + c_ticks - S_B) > m or
                    round_even_frac(a + c_ticks + S_B) - round_even_frac(b + c_ticks - S_B) > m):
                fail_b = True
                break
        if fail_b:
            bad_diag_b += 1

    assert bad_diag_a == 58, f"Expected 58 failed diagonal samples in Set A, got {bad_diag_a}"
    assert bad_diag_b == 84, f"Expected 84 failed diagonal samples in Set B, got {bad_diag_b}"

    # 4. Verify periodic walks for Set A (14 legs/period, open square at s_A) and Set B (8 legs/period, closed square at s_B)
    verts_a = load_walk_ticks(ROOT / "period_waymo_all.csv")
    verts_b = load_walk_ticks(ROOT / "period_waymo_high.csv")
    assert verts_a == turns_to_vertices(EXPECTED_TURNS_A)
    assert verts_b == turns_to_vertices(EXPECTED_TURNS_B)

    for verts, s_rad in ((verts_a, S_A), (verts_b, S_B)):
        min_coord = min(min(u, v) for u, v in verts)
        max_coord = max(max(u, v) + 31 * P for u, v in verts)
        assert min_coord - s_rad >= -32 * P, "Walk exits lower displacement box bound"
        assert max_coord + s_rad <= 64 * P, "Walk exits upper displacement box bound"

    for idx in range(len(verts_a) - 1):
        (u0, v0), (u1, v1) = verts_a[idx], verts_a[idx + 1]
        assert (u0 == u1 and v0 < v1) or (v0 == v1 and u0 < u1), f"Non-monotone axis leg in A at {idx}"
        for src, dst, a, b, m in rows_a:
            lhs1 = round_inward_upper(b + v1 + S_A) - round_inward_lower(a + u0 - S_A)
            lhs2 = round_inward_upper(a + u1 + S_A) - round_inward_lower(b + v0 - S_A)
            assert lhs1 <= m and lhs2 <= m, f"Set A walk failed on leg {idx} for {src}->{dst}"

    for idx in range(len(verts_b) - 1):
        (u0, v0), (u1, v1) = verts_b[idx], verts_b[idx + 1]
        assert (u0 == u1 and v0 < v1) or (v0 == v1 and u0 < u1), f"Non-monotone axis leg in B at {idx}"
        for src, dst, a, b, m in rows_b:
            lhs1 = round_even_int(b + v1 + S_B) - round_even_int(a + u0 - S_B)
            lhs2 = round_even_int(a + u1 + S_B) - round_even_int(b + v0 - S_B)
            assert lhs1 <= m and lhs2 <= m, f"Set B walk failed on leg {idx} for {src}->{dst}"

    print(
        f"PASS Waymo two-scan checks: A={len(rows_a)} queries (58/126 diag fails, 14-leg open walk [0, rho_A)), "
        f"B={len(rows_b)} queries (84/126 diag fails, 8-leg closed walk [0, rho_B])"
    )


if __name__ == "__main__":
    main()
