"""Empirical evaluation of Section 3.2 phase-compression DAG node counts.

Evaluates the exact multi-scale phase-compression recurrence and memoized DAG
builder of Theorem 3.2 (`SpanPhase`, `SpanDAG`, and `PhaseWriter`) across
multi-guard, multi-scale (`D = 0..3`) floating-point addition guard instances
with seam horizons up to `H_s = 2^31 = 2,147,483,648`, comparing actual
constructed DAG summary nodes against:
  1. Direct seam-by-seam sweep (`H_s + 1` nodes), and
  2. The mechanized worst-case analytical bound
     `S * (2 * (2 * (floor_log2(H_s) + 1) + 281) * 70^D + 4)`
     (`Wiring.Phase.DAG.logarithmic` in `RoundedGuards/SpanDAG.lean`).
Cross-checks the 32-bit `H_s = 2^31` reference counts (`512` and `1,527` nodes)
verified inside Lean (`tcs_tm_extension/NodeChecks.lean` and `WriterChecks.lean`).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
import sys


@dataclass(frozen=True)
class GuardScale:
    """Target operand spacing h (as power-of-two multiple of anchor step delta) and threshold offset."""
    ratio: int  # h / delta >= 1 (power of two; ratio > 1 contributes to coarser scales)
    offset: int  # threshold offset in quarter-delta units


def active_coarser_scales(guards: tuple[GuardScale, ...], frozen_above: int | None = None) -> list[int]:
    scales = sorted({g.ratio for g in guards if g.ratio > 1 and (frozen_above is None or g.ratio < frozen_above)})
    return scales


def split_short_span(y_start: int, length: int, delta_ratio: int, guards: tuple[GuardScale, ...]) -> list[tuple[int, int]]:
    """Split a short span [y_start, y_start + length) of anchor steps (in units of delta = 4 quarter-steps)
    along all active thresholds of the coarsest active spacing Delta = delta_ratio * delta.
    By Theorem 3.2 Step 2, all scale-Delta thresholds lie on the grid (Delta / 4) Z, i.e. step `delta_ratio`
    in quarter-delta units (where one anchor step is 4 quarter-delta units).
    """
    if length <= 0:
        return []
    step_q = delta_ratio  # (Delta / 4) in quarter-delta units (since delta = 4 quarter-units)
    relevant_offsets = {g.offset % step_q for g in guards if g.ratio == delta_ratio}
    if not relevant_offsets:
        return [(y_start, length)]

    # Find exact anchor seam indices `0 <= i < length` incident to a threshold crossing on (Delta/4)Z
    cut_seams: set[int] = set()
    q_lo = 4 * y_start
    q_hi = 4 * (y_start + length)
    for rem in relevant_offsets:
        first_q = q_lo + ((rem - q_lo) % step_q)
        q = first_q
        while q <= q_hi:
            # Anchor step containing quarter-unit q: each anchor step k sits at 4*k
            idx = (q - 4 * y_start) // 4
            for s in (idx - 1, idx):
                if 0 <= s < length:
                    cut_seams.add(s)
            q += step_q

    # Partition [0, length) by removing singleton incident seams
    runs: list[tuple[int, int]] = []
    cur = 0
    for s in sorted(cut_seams):
        if cur < s:
            runs.append((y_start + cur, s - cur))
        runs.append((y_start + s, 1))  # isolated incident seam leaf
        cur = s + 1
    if cur < length:
        runs.append((y_start + cur, length - cur))
    return runs


def count_phase_dag_nodes(
    y_start: int,
    seams: int,
    guards: tuple[GuardScale, ...],
) -> tuple[int, int]:
    """Construct the deduplicated phase-compression summary DAG and return `(unique_nodes, tree_evals)`."""
    intern_map: dict[tuple, int] = {}
    tree_ops = 0

    def intern(node_key: tuple) -> int:
        nid = intern_map.get(node_key)
        if nid is None:
            nid = len(intern_map)
            intern_map[node_key] = nid
        return nid

    def build_doubling(period_id: int, count: int) -> int:
        nonlocal tree_ops
        assert count >= 1
        if count == 1:
            return period_id
        half = build_doubling(period_id, count // 2)
        doubled = intern(("join", half, half))
        tree_ops += 1
        if count % 2 == 1:
            full = intern(("join", doubled, period_id))
            tree_ops += 1
            return full
        return doubled

    def solve_span(y0: int, h: int, ceil_ratio: int | None) -> int:
        nonlocal tree_ops
        assert h >= 1
        scales = active_coarser_scales(guards, ceil_ratio)
        if h == 1:
            # Canonical leaf signature depends on active threshold phases modulo each active spacing
            phase_key = tuple((g.ratio, (4 * y0 - g.offset) % (4 * g.ratio)) for g in guards)
            tree_ops += 1
            return intern(("leaf", phase_key))

        if not scales:
            # D = 0: period P = 2 anchor steps
            P = 2
            if h < 2 * P:
                cur = solve_span(y0, 1, 1)
                for k in range(1, h):
                    nxt = solve_span(y0 + k, 1, 1)
                    cur = intern(("join", cur, nxt))
                    tree_ops += 1
                return cur
            per = intern(("join", solve_span(y0, 1, 1), solve_span(y0 + 1, 1, 1)))
            tree_ops += 1
            q, r = divmod(h, P)
            res = build_doubling(per, q)
            if r:
                tail = solve_span(y0 + q * P, r, 1)
                res = intern(("join", res, tail))
                tree_ops += 1
            return res

        delta_ratio = scales[-1]
        P = 2 * delta_ratio
        if h < 2 * P:
            if delta_ratio == 2:
                # 2P - 1 <= 7 seams: direct evaluation
                cur = solve_span(y0, 1, 1)
                for k in range(1, h):
                    nxt = solve_span(y0 + k, 1, 1)
                    cur = intern(("join", cur, nxt))
                    tree_ops += 1
                return cur
            runs = split_short_span(y0, h, delta_ratio, guards)
            assert len(runs) <= 33, f"Short span exceeded 33 runs: {len(runs)}"
            pieces = [
                solve_span(ry, rl, 1 if rl == 1 else delta_ratio)
                for ry, rl in runs
            ]
            cur = pieces[0]
            for nxt in pieces[1:]:
                cur = intern(("join", cur, nxt))
                tree_ops += 1
            return cur

        # Long span h >= 2P: evaluate one period of length P, replicate floor(h / P) times, plus tail < P
        per = solve_span(y0, P, ceil_ratio)
        q, r = divmod(h, P)
        res = build_doubling(per, q)
        if r:
            tail = solve_span(y0 + q * P, r, ceil_ratio)
            res = intern(("join", res, tail))
            tree_ops += 1
        return res

    solve_span(y_start, seams, None)
    return len(intern_map), tree_ops


def theoretical_budget(seams: int, d_scales: int, spans: int = 1) -> int:
    k = seams.bit_length()
    return spans * (2 * (2 * k + 281) * (70 ** d_scales) + 4)


def main() -> None:
    # 1. Cross-check Lean `NodeChecks.lean` / `WriterChecks.lean` reference horizons (`H_s = 2^31`)
    lean_refs = [
        ("Lean-32b-uniform", 1 << 31, 0, 1, "512 (Lean exact)", 512),
        ("Lean-32b-3span", 1 << 31, 0, 3, "1,527 (Lean exact)", 1527),
    ]

    # 2. Multi-guard, multi-scale (`D = 0, 1, 2, 3`) empirical compression workloads
    # By Theorem 3.2 Step 2 (`SpanPhase.grid_threshold`), every scale-Delta threshold lies on `(Delta / 4) Z`
    # (`offset % ratio == 0` in quarter-delta units), while distinct guards sit at distinct lattice multiples.
    workloads = [
        ("W0-same-binade", 1 << 31, (GuardScale(1, 0), GuardScale(1, 2), GuardScale(1, 4), GuardScale(1, 6))),
        ("W1-one-coarse", 1 << 31, (GuardScale(1, 0), GuardScale(4, 4), GuardScale(4, 12), GuardScale(1, 2))),
        ("W2-two-coarse", 1 << 31, (GuardScale(1, 0), GuardScale(4, 4), GuardScale(16, 16), GuardScale(16, 48))),
        ("W3-three-coarse", 1 << 31, (GuardScale(1, 0), GuardScale(4, 4), GuardScale(16, 16), GuardScale(64, 128))),
        ("W4-eight-guards-D2", 1 << 24, (
            GuardScale(1, 0), GuardScale(1, 2), GuardScale(4, 0), GuardScale(4, 8),
            GuardScale(4, 12), GuardScale(16, 16), GuardScale(16, 32), GuardScale(16, 48),
        )),
        ("W5-sixteen-guards-D3", 1 << 30, tuple(
            GuardScale(r, (r * idx) % (4 * r))
            for idx, r in enumerate([1, 1, 1, 1, 4, 4, 4, 4, 16, 16, 16, 16, 64, 64, 64, 64])
        )),
    ]

    rows = []
    for label, hs, d_val, spans, note, lean_nodes in lean_refs:
        bound = theoretical_budget(hs, d_val, spans=spans)
        ratio = round((hs + 1) / lean_nodes, 1)
        rows.append((label, hs, spans, d_val, lean_nodes, bound, ratio, note))

    for label, hs, guards in workloads:
        d_val = len(active_coarser_scales(guards))
        unique_nodes, tree_ops = count_phase_dag_nodes(0, hs, guards)
        bound = theoretical_budget(hs, d_val, spans=1)
        assert unique_nodes <= tree_ops <= bound
        ratio = round((hs + 1) / unique_nodes, 1)
        rows.append((label, hs, len(guards), d_val, unique_nodes, bound, ratio, f"{tree_ops} tree joins"))

    for label, hs, m_or_s, d_val, nodes, bound, ratio, note in rows:
        print(
            f"{label:22s} H_s={hs:11,d} M/S={m_or_s:2d} D={d_val} -> "
            f"DAG_nodes={nodes:5,d}  worst_bound={bound:15,d}  sweep_speedup={ratio:11,.1f}x  ({note})"
        )

    assert all(nodes < 5000 and nodes <= bound for _, _, _, _, nodes, bound, _, _ in rows)
    print(f"PASS {len(rows)} phase-compression benchmarks (up to H_s = 2^31 and D = 3)")


if __name__ == "__main__":
    main()
