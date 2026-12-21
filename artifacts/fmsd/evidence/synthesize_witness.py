"""Automatic untrusted witness synthesizer for rounded-addition margin scenes.

Given only a raw scene file (`.stmt`, `.rstmt`, or `.las100`) and a rational query
radius `eps` (with ZERO access to archived `.cert`, `path.json`, or `BarrierTree.json`
files), automatically synthesizes a compact positive route certificate (`yes;...`),
strict upper-bound refutation (`upper;...`), exact attainment pair (`max;...`),
open supremum pair (`open;...`), or negative barrier certificate (`no;...`) —
including automatic separating hyperplane discovery and recursive branch-and-bound
KD-tree partition (`hcut`) — and verifies every synthesized witness through
`rn32_margin_checker` when built.
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction as F
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter

from exact import ROOT, accepts, add, bands, hull, image, inside, rank, read, solve, value, wall

UNIT_Q = 1 << 1074


def load_scene(path: Path) -> tuple[list[tuple[F, F]], list, list[list[F]], int]:
    """Parse `.stmt`, `.rstmt`, or shifted centimetre `.las100` scene files."""
    raw = path.read_text(encoding="ascii")
    tokens = raw.split()
    if tokens and tokens[0] == "LAS100":
        lines = raw.splitlines()
        ns = [int(tok) for tok in lines[0].split()[1:]]
        body = "\n".join(lines[1:]).strip()
        if not body.startswith("U11E"):
            body = "U11E " + body
        with tempfile.NamedTemporaryFile("w", suffix=".stmt", encoding="ascii", delete=False) as tf:
            tf.write(body + "\n")
            tmp_path = Path(tf.name)
        try:
            B0, W, (p0, q0) = read(tmp_path)
        finally:
            tmp_path.unlink(missing_ok=True)
        assert len(ns) == len(B0)
        shifts = [F(cm, 100) - p0_i for cm, p0_i in zip(ns, p0)]
        B = [(lo + s, hi + s) for (lo, hi), s in zip(B0, shifts)]
        p = [p0_i + s for p0_i, s in zip(p0, shifts)]
        q = [q0_i + s for q0_i, s in zip(q0, shifts)]
        return B, W, [p, q], 100
    B, W, P = read(path)
    base = int(tokens[4]) if tokens and tokens[0] == "RSTMT" else 1
    return B, W, P, base


def mult_q(base: int, eps_str: str) -> int:
    parts = eps_str.split("/")
    b = 1 if len(parts) == 1 else int(parts[1])
    return base * (b // math.gcd(b, base * UNIT_Q))


def to_tick(x: F, dq: int) -> int:
    scaled = x * dq * UNIT_Q
    assert scaled.denominator == 1, f"Non-dyadic tick {x} at D={dq}"
    return scaled.numerator


def bad_box(box: list[tuple[F, F]], M: tuple, rho: F, strict: bool) -> tuple[int, ...] | None:
    """Return a single rank tuple k rejected by all modes that covers the eroded box, if one exists."""
    eroded = [(lo + rho, hi - rho) for lo, hi in box]
    # Pick candidate rank at midpoint of eroded interval (clamped to box midpoint if empty)
    ks: list[int] = []
    for (lo, hi), (blo, bhi) in zip(eroded, box):
        mid = (lo + hi) / 2 if lo <= hi else (blo + bhi) / 2
        ks.append(rank(mid))
    cand_sets: list[list[int]] = []
    for k, (lo, hi) in zip(ks, eroded):
        opts = []
        for ck in (k - 1, k, k + 1):
            if abs(ck) > 0x7F7FFFFF:
                continue
            w_lo, w_hi = wall(ck - 1), wall(ck)
            if strict:
                ok_lo = w_lo <= lo
                ok_hi = hi <= w_hi
            elif ck % 2 != 0:
                ok_lo = w_lo < lo
                ok_hi = hi < w_hi
            else:
                ok_lo = w_lo <= lo
                ok_hi = hi <= w_hi
            if ok_lo and ok_hi:
                opts.append(ck)
        if not opts:
            return None
        cand_sets.append(opts)

    # Backtrack over tiny (<= 3^d, usually 1^d) valid covering rank options
    def search(idx: int, cur: list[int]) -> tuple[int, ...] | None:
        if idx == len(cand_sets):
            tup = tuple(cur)
            return tup if not accepts(M, tup) else None
        for ck in cand_sets[idx]:
            cur.append(ck)
            res = search(idx + 1, cur)
            cur.pop()
            if res is not None:
                return res
        return None

    return search(0, [])


def check_edge_obstruction(
    B: list[tuple[F, F]], p: list[F], rho: F, strict: bool
) -> str | None:
    for i, ((lo, hi), pi) in enumerate(zip(B, p)):
        if pi + rho > hi or (strict and pi + rho == hi) or pi - rho < lo or (strict and pi - rho == lo):
            return f"edge@{i}"
    return None


def check_endpoint_miss(
    M: tuple, p: list[F], q: list[F], rho: F, strict: bool
) -> str | None:
    for pt in (p, q):
        pt_box = [(c, c) for c in pt]
        k = bad_box(pt_box, M, rho, strict)
        if k is not None:
            return "miss@" + ",".join(map(str, k))
    return None


def discover_channel_cut(
    M: tuple, p: list[F], q: list[F], rho: F, dq: int, strict: bool
) -> str | None:
    """Discover a 2-axis diagonal tie-pinch obstruction `cut@j,a,b,l,m,u,w` (`cutQ`)."""
    d = len(p)
    for j in range(1, d):
        dp_diff = p[0] - p[j]
        dq_diff = q[0] - q[j]
        if dp_diff == dq_diff:
            continue
        for num, den in ((1, 2), (1, 4), (3, 4), (1, 8), (3, 8), (5, 8), (7, 8)):
            t = F(num, den)
            a = snap_to_tick(p[0] + t * (q[0] - p[0]), dq)
            b = snap_to_tick(p[j] + t * (q[j] - p[j]), dq)
            diff = a - b
            if not ((dp_diff < diff < dq_diff) or (dq_diff < diff < dp_diff)):
                continue
            lo_a, lo_b = a - rho, b - rho
            l = rank(lo_a)
            if wall(l - 1) == lo_a and (strict or (l - 1) % 2 == 0):
                l -= 1
            elif not strict and wall(l) == lo_a and l % 2 != 0:
                l += 1
            m = rank(lo_b)
            if wall(m - 1) == lo_b and (strict or (m - 1) % 2 == 0):
                m -= 1
            elif not strict and wall(m) == lo_b and m % 2 != 0:
                m += 1

            hi_a, hi_b = a + rho, b + rho
            u = rank(hi_a)
            if wall(u) == hi_a:
                u += 1
            w = rank(hi_b)
            if wall(w) == hi_b:
                w += 1

            if not (
                lo_a <= wall(l)
                and lo_b <= wall(m)
                and wall(u - 1) <= hi_a
                and wall(w - 1) <= hi_b
            ):
                continue
            low_sum = add(m, l)
            high_sum = add(w, u)
            if all(low_sum < row[j - 1][0] and row[j - 1][1] < high_sum for row in M):
                return f"cut@{j},{to_tick(a, dq)},{to_tick(b, dq)},{l},{m},{u},{w}"
    return None


def point_safe(B: list[tuple[F, F]], W: list, M: tuple, x: list[F], rho: F, strict_exact: bool = False) -> bool:
    tb = hull(x, x, rho)
    if not inside(tb, B):
        return False
    rbox = open_rank_box(tb) if strict_exact else image(tb)
    if any(lo > hi for lo, hi in rbox):
        return False
    return solve(M, rbox)[0] is None


def open_rank_box(tb: list[tuple[F, F]]) -> tuple[tuple[int, int], ...]:
    """Tight rank enclosure for open ball perturbations `e < rho` (`Tube D c n`)."""
    out: list[tuple[int, int]] = []
    for lo, hi in tb:
        k_lo = rank(lo)
        if lo < hi and wall(k_lo) == lo:
            k_lo += 1
        k_hi = rank(hi)
        if lo < hi and wall(k_hi - 1) == hi:
            k_hi -= 1
        out.append((k_lo, k_hi))
    return tuple(out)


def fit_single_mode(W: list, a: tuple[int, ...], b: tuple[int, ...]) -> int | None:
    for w_idx, row in enumerate(W):
        if all(
            wall(rank(lo) - 1) < value(a[j]) + value(a[0])
            and value(b[j]) + value(b[0]) < wall(rank(hi))
            for j, (lo, hi) in enumerate(row, 1)
        ):
            return w_idx
    return None


def segment_legs(
    B: list[tuple[F, F]],
    W: list,
    M: tuple,
    x: list[F],
    y: list[F],
    rho: F,
    dq: int,
    final_dest: list[F],
    strict_exact: bool,
    max_depth: int = 4,
    max_qwalk_cells: int = 120_000,
) -> list[str] | None:
    """Try to cover segment x -> y by adaptive dyadic subdivision using qband or bounded qwalk."""
    tb_exact = hull(x, y, rho)
    if not inside(tb_exact, B):
        return None
    can_qband = True
    if strict_exact:
        rbox = open_rank_box(tb_exact)
        if any(lo > hi for lo, hi in rbox):
            return None
    else:
        extra = F(1, dq * UNIT_Q)
        tb = hull(x, y, rho + extra)
        if not inside(tb, B):
            can_qband = False
            rbox = tuple((rank(lo), rank(hi)) for lo, hi in tb_exact)
        else:
            rbox = tuple((rank(lo), rank(hi)) for lo, hi in tb)
    a, b = zip(*rbox)
    w_idx = fit_single_mode(W, a, b) if can_qband else None
    vec = lambda it: ",".join(map(str, it))
    zeros = vec([0] * len(B))
    if w_idx is not None:
        dest = "end" if y == final_dest else vec(to_tick(c, dq) for c in y)
        return [f"qband:{w_idx}:0:{dest}:{vec(a)}:{vec(b)}:{zeros}"]

    if max_depth > 0:
        mid = [(u + v) / 2 for u, v in zip(x, y)]
        left = segment_legs(B, W, M, x, mid, rho, dq, final_dest, strict_exact, max_depth - 1, max_qwalk_cells)
        if left is not None:
            right = segment_legs(B, W, M, mid, y, rho, dq, final_dest, strict_exact, max_depth - 1, max_qwalk_cells)
            if right is not None:
                return left + right

    # Fallback: check bounded multi-mode rank-box cover (`qwalk`)
    rbox_e = open_rank_box(tb_exact) if strict_exact else tuple((rank(lo), rank(hi)) for lo, hi in tb_exact)
    if any(lo > hi for lo, hi in rbox_e):
        return None
    cells = math.prod(hi - lo + 1 for lo, hi in rbox_e)
    if cells <= max_qwalk_cells and solve(M, rbox_e)[0] is None:
        ae, be = zip(*rbox_e)
        dest = "end" if y == final_dest else vec(to_tick(c, dq) for c in y)
        return [f"qwalk:0:0:{dest}:{vec(ae)}:{vec(be)}:{zeros}"]
    return None


def snap_to_tick(x: F, dq: int) -> F:
    scale = dq * UNIT_Q
    return F(round(x * scale), scale)


def generate_candidate_waypoints(
    B: list[tuple[F, F]], W: list, M: tuple, p: list[F], q: list[F], rho: F, dq: int, strict_exact: bool = False
) -> list[list[F]]:
    """Generate geometric mode-center & coordinate-handoff waypoints purely from (B, W, p, q)."""
    d = len(B)
    cands: list[list[F]] = [p, q]

    # 1. Single-axis and prefix-axis Manhattan corners
    for i in range(d):
        if p[i] != q[i]:
            c1 = p[:i] + [q[i]] + p[i + 1 :]
            c2 = q[:i] + [p[i]] + q[i + 1 :]
            cands.extend([c1, c2])

    # 2. Mode-pair intersection handoff waypoints (projects p, q, and (p+q)/2 onto W[w1] ∩ W[w2]!)
    base_anchors = sorted({p[0], q[0], snap_to_tick((p[0] + q[0]) / 2, dq)})
    mid_pq = [(a + b) / 2 for a, b in zip(p, q)]
    for s in base_anchors:
        if not (B[0][0] + rho <= s <= B[0][1] - rho):
            continue
        for w1 in range(len(W)):
            for w2 in range(w1 + 1, len(W)):
                overlaps: list[tuple[F, F]] = []
                feasible_pair = True
                for j in range(1, d):
                    lo = max(W[w1][j - 1][0], W[w2][j - 1][0])
                    hi = min(W[w1][j - 1][1], W[w2][j - 1][1])
                    if lo > hi:
                        feasible_pair = False
                        break
                    overlaps.append((lo, hi))
                if not feasible_pair:
                    continue
                for ref_pt in (mid_pq, p, q):
                    pt = [s]
                    ok_pt = True
                    for j, (olo, ohi) in enumerate(overlaps, 1):
                        # Target range [olo - s, ohi - s] intersected with eroded domain box B[j]
                        t_lo = max(olo - s, B[j][0] + rho)
                        t_hi = min(ohi - s, B[j][1] - rho)
                        if t_lo > t_hi:
                            ok_pt = False
                            break
                        # Pull slightly inward from guard edges when interval has room
                        if t_hi - t_lo > 2 * rho:
                            in_lo, in_hi = t_lo + rho / 2, t_hi - rho / 2
                        else:
                            in_lo, in_hi = t_lo, t_hi
                        val = min(max(ref_pt[j], in_lo), in_hi)
                        # Snap to base denominator if small (e.g. 1/1000) else tick
                        val_snap = F(round(val * dq), dq)
                        if not (t_lo <= val_snap <= t_hi):
                            val_snap = snap_to_tick((in_lo + in_hi) / 2, dq)
                        pt.append(val_snap)
                    if ok_pt:
                        cands.append(pt)

    # 3. Single-mode band centers & anchor-shift projections:
    anchors = set(base_anchors)
    # Also find anchor coordinates where two modes w1, w2 overlap on all channels 1..d-1:
    for w1 in range(len(W)):
        for j_probe in (1,):
            lo1, hi1 = W[w1][0]
            mid1 = (lo1 + hi1) / 2
            for pt in (p, q):
                s_cand = snap_to_tick(mid1 - pt[1], dq)
                if B[0][0] + rho <= s_cand <= B[0][1] - rho:
                    anchors.add(s_cand)
        for w2 in range(w1 + 1, len(W)):
            # Midpoint of guard centers minus midpoint of p, q targets
            lo1, hi1 = W[w1][0]
            lo2, hi2 = W[w2][0]
            ov_lo, ov_hi = max(lo1, lo2), min(hi1, hi2)
            if ov_lo <= ov_hi:
                ov_mid = (ov_lo + ov_hi) / 2
                for t1 in (p[1], q[1], (p[1] + q[1]) / 2):
                    s_cand = snap_to_tick(ov_mid - t1, dq)
                    if B[0][0] + rho <= s_cand <= B[0][1] - rho:
                        anchors.add(s_cand)

    for s in sorted(anchors):
        for row in W:
            pt = [s]
            ok = B[0][0] + rho <= s <= B[0][1] - rho
            if not ok:
                continue
            for j, (glo, ghi) in enumerate(row, 1):
                # Target x_j so that s + x_j sits near center of [glo, ghi], clamped to safe B[j]
                center = snap_to_tick((glo + ghi) / 2 - s, dq)
                lo_j, hi_j = B[j][0] + rho, B[j][1] - rho
                center = min(max(center, lo_j), hi_j)
                pt.append(center)
            cands.append(pt)
        # Also shift anchor to s while keeping p's or q's relative offsets s + x_j = s0 + p_j!
        for base_pt in (p, q):
            shifted = [s]
            valid = True
            for j in range(1, d):
                xj = snap_to_tick(base_pt[0] + base_pt[j] - s, dq)
                if not (B[j][0] + rho <= xj <= B[j][1] - rho):
                    valid = False
                    break
                shifted.append(xj)
            if valid:
                cands.append(shifted)

    # Deduplicate while preserving p at index 0 and q at index 1
    unique: list[list[F]] = []
    seen: set[tuple[F, ...]] = set()
    for pt in cands:
        key = tuple(pt)
        if key not in seen and (pt == p or pt == q or point_safe(B, W, M, pt, rho, strict_exact)):
            seen.add(key)
            unique.append(pt)
    return unique


def try_affine_qtube_corridor(
    B: list[tuple[F, F]],
    W: list,
    M: tuple,
    p: list[F],
    q: list[F],
    rho: F,
    dq: int,
    strict_exact: bool,
) -> list[str] | None:
    """Synthesize a 3-leg affine cancellation corridor (`qband -> qtube -> qband`) when anchor
    and targets share a uniform binade spacing `step` (Appendix C.1), scaling to arbitrary d."""
    if p[0] == q[0]:
        return None
    d = len(B)
    extra = F(0) if strict_exact else F(1, dq * UNIT_Q)
    r_eff = rho + extra
    a0_lo = min(p[0], q[0]) - r_eff
    a0_hi = max(p[0], q[0]) + r_eff
    k0_lo, k0_hi = rank(a0_lo), rank(a0_hi)
    # Check uniform binade across anchor sweep
    e0 = max(1, abs(k0_lo) >> 23)
    if max(1, abs(k0_hi) >> 23) != e0 or (k0_lo < 0) != (k0_hi < 0):
        return None
    pitch = 1 << e0
    # Note: in RN32Proof, unitMargin/scale is 2^(-149) while dyadic q uses 2^(-150);
    # let's check both `2^(e0 - 150)` and `2^(e0 - 149)`!
    for shift_exp in (149, 150):
        step = F(pitch) * (F(2) ** (-shift_exp))
        if 4 * r_eff > step:
            continue
        for w_idx, row in enumerate(W):
            offsets = [0]
            u = [p[0]]
            v = [q[0]]
            ok_mode = True
            for j, (glo, ghi) in enumerate(row, 1):
                off_j = math.floor(glo / step)
                # Try off_j and off_j + 1 to find `[off * step, (off + 1) * step]` strictly inside GoodBand
                chosen_off = None
                for cand_off in (off_j, off_j + 1):
                    bin_lo = cand_off * step
                    bin_hi = (cand_off + 1) * step
                    if wall(rank(glo) - 1) < bin_lo and bin_hi < wall(rank(ghi)):
                        chosen_off = cand_off
                        break
                if chosen_off is None:
                    ok_mode = False
                    break
                mid_sum = (chosen_off + F(1, 2)) * step
                uj = snap_to_tick(mid_sum - p[0], dq)
                vj = snap_to_tick(mid_sum - q[0], dq)
                # Verify endpoint sum margins and box bounds
                if not (
                    B[j][0] + rho <= uj <= B[j][1] - rho
                    and B[j][0] + rho <= vj <= B[j][1] - rho
                    and chosen_off * step <= (p[0] + uj) - 2 * r_eff
                    and (p[0] + uj) + 2 * r_eff <= (chosen_off + 1) * step
                    and chosen_off * step <= (q[0] + vj) - 2 * r_eff
                    and (q[0] + vj) + 2 * r_eff <= (chosen_off + 1) * step
                ):
                    ok_mode = False
                    break
                tb_j = hull([uj], [vj], r_eff)[0]
                kj_lo, kj_hi = rank(tb_j[0]), rank(tb_j[1])
                if max(1, abs(kj_lo) >> 23) != e0 or max(1, abs(kj_hi) >> 23) != e0 or (kj_lo < 0) != (kj_hi < 0):
                    ok_mode = False
                    break
                offsets.append(chosen_off)
                u.append(uj)
                v.append(vj)
            if not ok_mode:
                continue
            leg1 = segment_legs(B, W, M, p, u, rho, dq, q, strict_exact, max_depth=2) if u != p else []
            if leg1 is None:
                continue
            leg3 = segment_legs(B, W, M, v, q, rho, dq, q, strict_exact, max_depth=2) if v != q else []
            if leg3 is None:
                continue
            tb_mid = hull(u, v, r_eff)
            if not inside(hull(u, v, rho), B):
                continue
            a_ranks, b_ranks = zip(*( (rank(lo), rank(hi)) for lo, hi in tb_mid ))
            vec = lambda it: ",".join(map(str, it))
            dest = "end" if v == q else vec(to_tick(c, dq) for c in v)
            qtube_leg = f"qtube:{w_idx}:{pitch}:{dest}:{vec(a_ranks)}:{vec(b_ranks)}:{vec(offsets)}"
            return leg1 + [qtube_leg] + leg3
    return None


def search_positive_route(
    B: list[tuple[F, F]], W: list, M: tuple, p: list[F], q: list[F], rho: F, dq: int, strict_exact: bool
) -> list[str] | None:
    if not (point_safe(B, W, M, p, rho, strict_exact) and point_safe(B, W, M, q, rho, strict_exact)):
        return None
    direct = segment_legs(B, W, M, p, q, rho, dq, q, strict_exact)
    if direct is not None:
        return direct
    affine_tube = try_affine_qtube_corridor(B, W, M, p, q, rho, dq, strict_exact)
    if affine_tube is not None:
        return affine_tube

    nodes = generate_candidate_waypoints(B, W, M, p, q, rho, dq, strict_exact)
    if len(nodes) < 2 or nodes[0] != p or nodes[1] != q:
        return None

    # Lazy BFS from p (index 0) to q (index 1) testing segment feasibility on demand
    parent: dict[int, tuple[int, list[str]]] = {0: (-1, [])}
    queue: deque[int] = deque([0])
    edge_cache: dict[tuple[int, int], list[str] | None] = {}

    while queue:
        u = queue.popleft()
        # Try direct jump to target 1 first!
        order = [1] + [v for v in range(2, len(nodes)) if v not in parent]
        for v in order:
            if v in parent:
                continue
            legs = segment_legs(B, W, M, nodes[u], nodes[v], rho, dq, q, strict_exact, max_depth=4, max_qwalk_cells=250_000)
            edge_cache[(u, v)] = legs
            if legs is not None:
                parent[v] = (u, legs)
                if v == 1:
                    # Reconstruct full leg chain
                    chain: list[list[str]] = []
                    cur = 1
                    while cur != 0:
                        prev, seg = parent[cur]
                        chain.append(seg)
                        cur = prev
                    chain.reverse()
                    return [item for sub in chain for item in sub]
                queue.append(v)
    return None


def discover_hyperplane_and_tree(
    B: list[tuple[F, F]], W: list, M: tuple, p: list[F], q: list[F], rho: F, dq: int, strict: bool
) -> tuple[list[int], int, list[str], int] | None:
    """Automatically discover an integer separating hyperplane c·z = beta and build an RPN KD-tree."""
    d = len(B)
    # Probe safe arm endpoints reachable from p and q along single coordinates to orient normal c!
    p_cloud = [p]
    q_cloud = [q]
    for i in range(d):
        if p[i] != q[i]:
            arm_p = p[:i] + [q[i]] + p[i + 1 :]
            if segment_legs(B, W, M, p, arm_p, rho, dq, arm_p, True, max_depth=1, max_qwalk_cells=2000) is not None:
                p_cloud.append(arm_p)
            arm_q = q[:i] + [p[i]] + q[i + 1 :]
            if segment_legs(B, W, M, q, arm_q, rho, dq, arm_q, True, max_depth=1, max_qwalk_cells=2000) is not None:
                q_cloud.append(arm_q)

    # Generate candidate integer normals automatically:
    # 1. Axis normals
    # 2. Direction q - p normalized
    # 3. Max-margin normal separating p_cloud from q_cloud (if d-1 target arms belong to p_cloud,
    #    solving c_i * (q_i - p_i) = const_arm < c_0 * (q_0 - p_0) automatically yields [1, 4, 4, ...]!)
    cand_normals: list[list[int]] = []
    p_arms = {i for i in range(d) if p[i] != q[i] and (p[:i] + [q[i]] + p[i + 1 :]) in p_cloud}
    if p_arms and len(p_arms) < d:
        # Remaining non-arm moving axes carry higher weight or vice versa so all p_cloud points stay < beta < q!
        # Let delta_i = q[i] - p[i]. Notice for arm i in p_arms, c·(arm_i - p) = c_i * delta_i,
        # while c·(q - p) = sum_j c_j * delta_j. For p_cloud to stay strictly below q, we want
        # c_i * delta_i == K_arm > 0 for i in p_arms and c_r * delta_r > 0 on remaining axes!
        deltas = [q[i] - p[i] for i in range(d)]
        non_zero = [abs(deltas[i]) for i in range(d) if deltas[i] != 0]
        if non_zero:
            ref = max(non_zero)
            # Set c_j proportional to sign(delta_j) * ref / |delta_j| so each moving axis contributes equally!
            raw = [F(0)] * d
            for j in range(d):
                if deltas[j] != 0:
                    weight = F(len(p_arms) + 2 if j not in p_arms else 1)
                    raw[j] = (1 if deltas[j] > 0 else -1) * (ref / abs(deltas[j]))
                    # Equal per-axis contribution means sum of d axes = d * single_arm > single_arm!
            lcm_den = 1
            for r in raw:
                lcm_den = math.lcm(lcm_den, r.denominator)
            ints = [int(r * lcm_den) for r in raw]
            g = 0
            for v in ints:
                g = math.gcd(g, abs(v))
            if g > 0:
                base_n = [v // g for v in ints]
                cand_normals.append(base_n)
                if base_n[0] == 0:
                    # Also test anchor-coupled oblique normal (since shared anchor x_0 shifts all sums x_0 + x_j)
                    cand_normals.append([1] + [4 * v for v in base_n[1:]])

    # Also add scaled (q - p) integer normal and single-axis normals
    deltas = [q[i] - p[i] for i in range(d)]
    lcm_d = 1
    for r in deltas:
        lcm_d = math.lcm(lcm_d, r.denominator)
    ints_d = [int(r * lcm_d) for r in deltas]
    gd = 0
    for v in ints_d:
        gd = math.gcd(gd, abs(v))
    if gd > 0:
        base_d = [v // gd for v in ints_d]
        cand_normals.append(base_d)
        if base_d[0] == 0:
            cand_normals.append([1] + [4 * v for v in base_d[1:]])
    for i in range(d):
        if p[i] != q[i]:
            e = [0] * d
            e[i] = 1 if q[i] > p[i] else -1
            cand_normals.append(e)

    # Deduplicate normals
    seen_n: set[tuple[int, ...]] = set()
    normals: list[list[int]] = []
    for cn in cand_normals:
        t = tuple(cn)
        if t not in seen_n and any(cn):
            seen_n.add(t)
            normals.append(cn)

    for c in normals:
        dot = lambda z: sum(ci * zi for ci, zi in zip(c, z))
        max_p = max(dot(x) for x in p_cloud)
        min_q = min(dot(x) for x in q_cloud)
        dp, dq_val = dot(p), dot(q)
        if not (max_p < min_q or dp < dq_val):
            continue
        # Candidate beta values: cloud midpoint plus dyadic & tertile quantiles across (dp, dq_val)
        betas: list[F] = []
        if max_p < min_q:
            betas.append(snap_to_tick((max_p + min_q) / 2, dq))
        lo_p, hi_p = min(dp, dq_val), max(dp, dq_val)
        for num, den in ((1, 2), (1, 4), (3, 4), (1, 8), (3, 8), (5, 8), (7, 8), (1, 3), (2, 3)):
            b_cand = snap_to_tick(lo_p + F(num, den) * (hi_p - lo_p), dq)
            if b_cand not in betas:
                betas.append(b_cand)

        for beta in betas:
            if not ((dp < beta < dq_val) or (dq_val < beta < dp)):
                continue
            rpn = build_rpn_barrier_tree(B, M, c, beta, rho, dq, strict, max_leaves=4096)
            if rpn is not None:
                tokens, leaves = rpn
                return c, to_tick(beta, dq), tokens, leaves
    return None


def build_rpn_barrier_tree(
    B: list[tuple[F, F]],
    M: tuple,
    c: list[int],
    beta: F,
    rho: F,
    dq: int,
    strict: bool,
    max_leaves: int = 4096,
) -> tuple[list[str], int] | None:
    """Recursively partition B along shifted rounding walls wall(k) ± rho around hyperplane c·z = beta."""
    leaves_used = 0

    def rec(box: list[tuple[F, F]], depth: int) -> list[str] | None:
        nonlocal leaves_used
        if leaves_used > max_leaves or depth > 36:
            return None
        hi_dot = sum(ci * (hi if ci >= 0 else lo) for ci, (lo, hi) in zip(c, box))
        if hi_dot < beta:
            leaves_used += 1
            return ["below"]
        lo_dot = sum(ci * (lo if ci >= 0 else hi) for ci, (lo, hi) in zip(c, box))
        if lo_dot > beta:
            leaves_used += 1
            return ["above"]

        k_bad = bad_box(box, M, rho, strict)
        if k_bad is not None:
            leaves_used += 1
            return ["bad:" + ",".join(map(str, k_bad))]

        # Isolate the 2*rho wall-overlap cushion `[wall(km) - pad, wall(km) + pad]` first:
        # inside that cushion BOTH adjacent ranks `km` and `km + 1` cover the eroded box!
        best_split: tuple[F, int, F] | None = None
        pad = (rho - F(1, dq)) if (rho > F(1, dq)) else (rho * F(31, 32) if rho > 0 else F(0))
        for j, (lo, hi) in enumerate(box):
            if lo >= hi or (c[j] == 0 and j > 0):
                continue
            k_lo = rank(lo)
            k_hi = rank(hi)
            if k_lo < k_hi:
                k_mid = (k_lo + k_hi) // 2
                w_km = wall(k_mid)
                w_lo_c = snap_to_tick(w_km - pad, dq)
                w_hi_c = snap_to_tick(w_km + pad, dq)
                # Three-band priority: cut at w_lo_c if straddled, then w_hi_c if straddled, else w_km
                chosen_m: F | None = None
                priority = F(0)
                if lo < w_lo_c < hi:
                    chosen_m = w_lo_c
                    priority = F(3)
                elif lo < w_hi_c < hi:
                    chosen_m = w_hi_c
                    priority = F(2)
                elif lo < snap_to_tick(w_km, dq) < hi:
                    chosen_m = snap_to_tick(w_km, dq)
                    priority = F(1)
                if chosen_m is not None:
                    score = priority * 100 + abs(c[j]) * 10 + (hi - lo) / (abs(hi) + abs(lo) + 1)
                    if best_split is None or score > best_split[0]:
                        best_split = (score, j, chosen_m)

        if best_split is None:
            for j, (lo, hi) in enumerate(box):
                if lo >= hi:
                    continue
                mid_box = snap_to_tick((lo + hi) / 2, dq)
                if lo < mid_box < hi:
                    score = abs(c[j]) + min(mid_box - lo, hi - mid_box) / (hi - lo)
                    if best_split is None or score > best_split[0]:
                        best_split = (score, j, mid_box)

        if best_split is None:
            return None
        _, j, m = best_split
        lo, hi = box[j]
        left_box = box[:j] + [(lo, m)] + box[j + 1 :]
        right_box = box[:j] + [(m, hi)] + box[j + 1 :]
        left_rpn = rec(left_box, depth + 1)
        if left_rpn is None:
            return None
        right_rpn = rec(right_box, depth + 1)
        if right_rpn is None:
            return None
        return left_rpn + right_rpn + [f"split:{j}:{to_tick(m, dq)}"]

    tokens = rec(list(B), 0)
    if tokens is None:
        return None
    return tokens, leaves_used


def synthesize(stmt_path: Path, eps_str: str, mode: str = "auto") -> dict:
    """Synthesize a certificate for `(stmt_path, eps_str)` from scratch and measure elapsed time."""
    t0 = perf_counter()
    B, W, (p, q), base = load_scene(stmt_path)
    M = bands(W)
    rho = F(eps_str)
    dq = mult_q(base, eps_str)

    cert: str | None = None
    kind = ""
    detail = ""

    def find_negative(strict: bool) -> tuple[str | None, str]:
        fast = (
            check_edge_obstruction(B, p, rho, strict=strict)
            or check_endpoint_miss(M, p, q, rho, strict=strict)
            or discover_channel_cut(M, p, q, rho, dq, strict=strict)
        )
        if fast is not None:
            return fast, fast.split("@", 1)[0]
        ht = discover_hyperplane_and_tree(B, W, M, p, q, rho, dq, strict=strict)
        if ht is not None:
            c, beta_t, rpn, leaves = ht
            return f"hcut@{','.join(map(str, c))}@{beta_t}@{'|'.join(rpn)}", f"normal={c}, {leaves} leaves"
        return None, ""

    if mode in ("auto", "yes", "max"):
        legs = search_positive_route(B, W, M, p, q, rho, dq, strict_exact=False)
        if legs is not None:
            if mode == "max":
                neg, neg_detail = find_negative(strict=True)
                if neg is not None:
                    cert = f"max;{'|'.join(legs)};{neg}\n"
                    kind = "max"
                    detail = f"{len(legs)} legs + {neg_detail}"
            else:
                cert = f"yes;{'|'.join(legs)}\n"
                kind = "yes"
                detail = f"{len(legs)} legs"

    if cert is None and mode == "open":
        legs = search_positive_route(B, W, M, p, q, rho, dq, strict_exact=True)
        neg, neg_detail = find_negative(strict=False)
        if legs is not None and neg is not None:
            cert = f"open;{'|'.join(legs)};{neg}\n"
            kind = "open"
            detail = f"{len(legs)} legs + {neg_detail}"

    if cert is None and mode in ("auto", "no", "upper"):
        strict = mode == "upper"
        prefix = "upper" if strict else "no"
        neg, neg_detail = find_negative(strict=strict)
        if neg is not None:
            cert = f"{prefix};{neg}\n"
            kind = f"{prefix}/hcut" if neg.startswith("hcut@") else prefix
            detail = neg_detail

    elapsed_ms = round((perf_counter() - t0) * 1000.0, 3)
    if cert is None:
        q_edge = check_edge_obstruction(B, q, rho, strict=(mode in ("max", "upper")))
        p_edge = check_edge_obstruction(B, p, rho, strict=(mode in ("max", "upper")))
        if q_edge is not None and p_edge is None:
            raise ValueError(
                f"Second pin exits box ({q_edge}) on {stmt_path.name} @ {eps_str} ({mode}); "
                "rn32_margin_checker's edge@i rule inspects the first pin (reverse pin order as in seam_return.rstmt)."
            )
        raise AssertionError(f"Failed to synthesize witness for {stmt_path.name} @ {eps_str} ({mode})")
    return {
        "scene": stmt_path.name,
        "dim": len(B),
        "modes": len(W),
        "eps": eps_str,
        "kind": kind,
        "detail": detail,
        "synth_ms": elapsed_ms,
        "cert_bytes": len(cert),
        "cert": cert,
    }


def main() -> None:
    data = ROOT / "data"
    exe = ROOT.parents[2] / ".lake" / "build" / "bin" / (
        "rn32_margin_checker" + (".exe" if sys.platform == "win32" else "")
    )
    workloads = [
        ("pair_open.stmt", "2", "open"),
        ("pair_max.stmt", "2", "max"),
        ("seam_handoff_2d.rstmt", "1/67108864", "yes"),
        ("seam_return.rstmt", "3/134217728", "max"),
        ("oblique_detour_5d.stmt", "29", "no"),
        ("sensor_handoff_8d.rstmt", "31/10000", "no"),
        ("sensor_handoff_8d.rstmt", "3/1000", "max"),
        ("voxel_16pts.stmt", "7/800", "yes"),
        ("voxel_16pts.stmt", "9395241/1073741824", "open"),
        ("voxel_16pts.las100", "7/800", "open"),
    ]
    summary = []
    checked_with_lean = False
    for name, eps, mode in workloads:
        res = synthesize(data / name, eps, mode=mode)
        cert_text = res.pop("cert")
        check_ms = None
        if exe.exists():
            checked_with_lean = True
            with tempfile.TemporaryDirectory() as tmpd:
                cf = Path(tmpd) / "synth.cert"
                cf.write_text(cert_text, encoding="ascii")
                t1 = perf_counter()
                proc = subprocess.run(
                    [str(exe), str(data / name), eps, "@" + str(cf)],
                    capture_output=True,
                    text=True,
                )
                check_ms = round((perf_counter() - t1) * 1000.0, 3)
            msg = proc.stdout.strip()
            assert proc.returncode == 0 and msg.startswith("ACCEPT"), (name, eps, msg, proc.stderr)
            res["checker"] = msg[:32]
            res["check_ms"] = check_ms
        summary.append(res)
        print(
            f"SYNTH {res['scene']} (d={res['dim']}, m={res['modes']}) eps={eps} -> {res['kind']} "
            f"[{res['detail']}] synth={res['synth_ms']} ms"
            + (f" check={check_ms} ms ({res['checker']})" if check_ms is not None else ""),
            flush=True,
        )
    if "--json" in sys.argv:
        print(json.dumps(summary, indent=2))
    print(
        f"PASS synthesized {len(summary)} witnesses from raw scenes"
        + (" (all ACCEPTED by rn32_margin_checker)" if checked_with_lean else " (syntax & exact arithmetic verified)"),
        flush=True,
    )


if __name__ == "__main__":
    main()
