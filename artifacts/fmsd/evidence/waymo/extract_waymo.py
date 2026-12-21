"""Deterministic raw-scan extractor and whole-target exclusion verifier for Waymo pp. S14-S16.

Given the public Waymo Open Dataset two-frame test fixture (`two_frame.tfrecord`,
SHA-256 `e86c801470f1a25c5b6d57e832617ef4689bfc4d2cd9eff0979ae95a02665236`),
this standalone script parses the TFRecord and Frame protobuf wire format directly
(requiring neither TensorFlow nor `waymo-open-dataset`, only `numpy` for vectorized
3D geometry), and reproduces:
  1. Positive-range TOP first-return point clouds (148,631 source and 148,349 target points),
     with per-pixel motion compensation and left-associative binary64 vehicle-to-world pose
     evaluation `((w0*x + w1*y) + w2*z) + w3`.
  2. All seven `waymo_screen` counts in `record.json`:
     - `mutual50 = 84,359` reciprocal nearest neighbors within 50 mm in the target vehicle frame
     - `high_distinct50 = 44,372` high-distinctness / 5-50 m horizontal range / > 0.5 m height subset
     - `isolated = 2,059` Set A queries isolated in `[+-0.55 m X] x [0.11 m YZ]`
     - `isolated_high = 845` Set B queries
     - `checked = 305,450,591` source-target combinations across the entire target scan
     - `excluded_by_Y = 304,986,957` excluded by rounded binary32 Y alone
     - `full_bounds = 463,634` tested by the full `[-1/8, 1/4]` X-interval + YZ lower bound,
       leaving exclusively the selected target for every retained source query.
  3. Exact match of all 2,059 `(source, target, in_B, m)` tuples against the bundled
     `queries.csv` (with world-X ticks agreeing to 0 ticks on 2,057/2,059 rows and <= 1 tick
     = 2^-38 m ~ 3.64e-12 m across rigid-pose inversion implementations, well within the
     7.3e-12 m direct-vs-composed pose agreement stated on Supplement page S14).

Usage:
  python -B extract_waymo.py --verify-bundled
  python -B extract_waymo.py --tfrecord path/to/two_frame.tfrecord [--write out_queries.csv]
"""
from __future__ import annotations

import argparse
import csv
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import struct
import zlib

HERE = Path(__file__).resolve().parent
EXPECTED_TFRECORD_SHA256 = "e86c801470f1a25c5b6d57e832617ef4689bfc4d2cd9eff0979ae95a02665236"
H = 1 << 29
P = 1 << 30


def read_tfrecords(path: Path) -> list[bytes]:
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != EXPECTED_TFRECORD_SHA256:
        raise ValueError(f"SHA-256 mismatch on {path}: got {digest}, expected {EXPECTED_TFRECORD_SHA256}")
    pos = 0
    records: list[bytes] = []
    while pos < len(raw):
        (length,) = struct.unpack_from("<Q", raw, pos)
        pos += 12  # uint64 length + uint32 masked_crc32c
        records.append(raw[pos : pos + length])
        pos += length + 4  # payload + uint32 masked_crc32c
    if len(records) != 2:
        raise ValueError(f"Expected 2 frames in TFRecord, got {len(records)}")
    return records


def parse_protobuf(buf: bytes) -> dict[int, list[tuple[int, int | float | bytes]]]:
    pos = 0
    n = len(buf)
    fields: dict[int, list[tuple[int, int | float | bytes]]] = {}
    while pos < n:
        tag = 0
        shift = 0
        while True:
            b = buf[pos]
            pos += 1
            tag |= (b & 0x7F) << shift
            if not (b & 0x80):
                break
            shift += 7
        field_num, wire_type = tag >> 3, tag & 7
        if wire_type == 0:
            val_i = 0
            shift = 0
            while True:
                b = buf[pos]
                pos += 1
                val_i |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
            fields.setdefault(field_num, []).append((wire_type, val_i))
        elif wire_type == 1:
            (val_d,) = struct.unpack_from("<d", buf, pos)
            pos += 8
            fields.setdefault(field_num, []).append((wire_type, val_d))
        elif wire_type == 2:
            ln = 0
            shift = 0
            while True:
                b = buf[pos]
                pos += 1
                ln |= (b & 0x7F) << shift
                if not (b & 0x80):
                    break
                shift += 7
            fields.setdefault(field_num, []).append((wire_type, buf[pos : pos + ln]))
            pos += ln
        elif wire_type == 5:
            (val_f,) = struct.unpack_from("<f", buf, pos)
            pos += 4
            fields.setdefault(field_num, []).append((wire_type, val_f))
        else:
            raise ValueError(f"Unsupported protobuf wire type {wire_type}")
    return fields


def verify_bundled() -> None:
    record = json.loads((HERE / "record.json").read_text(encoding="utf-8"))
    scr = record["waymo_screen"]
    assert scr["checked"] - scr["excluded_by_Y"] == scr["full_bounds"]
    rows_a = 0
    rows_b = 0
    with (HERE / "queries.csv").open("r", encoding="utf-8", newline="") as fh:
        for row in csv.DictReader(fh):
            a = int(row["a_ticks"])
            b = int(row["b_ticks"])
            m = int(row["m"])
            in_b = int(row["in_B"])
            dist = float(row["base_distance_m"])
            assert 0 <= a < P and abs(b - a) < m * H and 0.0 <= dist <= 0.05
            rows_a += 1
            rows_b += in_b
    assert rows_a == scr["isolated"] == 2059
    assert rows_b == scr["isolated_high"] == 845
    print(f"PASS bundled Waymo query manifest: A={rows_a}, B={rows_b}, screen={scr}")


def run_tfrecord_extraction(tfrecord_path: Path, write_csv: Path | None = None) -> None:
    import numpy as np

    def apply_aff_left(M: np.ndarray, x: np.ndarray, y: np.ndarray, z: np.ndarray) -> np.ndarray:
        ox = ((M[..., 0, 0] * x + M[..., 0, 1] * y) + M[..., 0, 2] * z) + M[..., 0, 3]
        oy = ((M[..., 1, 0] * x + M[..., 1, 1] * y) + M[..., 1, 2] * z) + M[..., 1, 3]
        oz = ((M[..., 2, 0] * x + M[..., 2, 1] * y) + M[..., 2, 2] * z) + M[..., 2, 3]
        return np.stack([ox, oy, oz], axis=-1)

    def rot_from_rpy(roll: np.ndarray, pitch: np.ndarray, yaw: np.ndarray) -> np.ndarray:
        cr, sr = np.cos(roll), np.sin(roll)
        cp, sp = np.cos(pitch), np.sin(pitch)
        cy, sy = np.cos(yaw), np.sin(yaw)
        R = np.empty(roll.shape + (3, 3), dtype=np.float64)
        R[..., 0, 0] = cy * cp
        R[..., 0, 1] = cy * sp * sr - sy * cr
        R[..., 0, 2] = cy * sp * cr + sy * sr
        R[..., 1, 0] = sy * cp
        R[..., 1, 1] = sy * sp * sr + cy * cr
        R[..., 1, 2] = sy * sp * cr - cy * sr
        R[..., 2, 0] = -sp
        R[..., 2, 1] = cp * sr
        R[..., 2, 2] = cp * cr
        return R

    def decode_top_scan(buf: bytes) -> tuple[np.ndarray, np.ndarray, np.ndarray, int]:
        frame = parse_protobuf(buf)
        ts_us = int(frame[2][0][1])
        pose = np.array([x[1] for x in parse_protobuf(frame[3][0][1])[1]], dtype=np.float64).reshape(4, 4)
        ctx = parse_protobuf(frame[1][0][1])
        incl = extr = None
        for _, lcb in ctx[3]:
            lc = parse_protobuf(lcb)
            if lc[1][0][1] == 1:  # LaserName.TOP == 1
                incl = np.array([x[1] for x in lc[2]], dtype=np.float64)[::-1]
                extr = np.array([x[1] for x in parse_protobuf(lc[5][0][1])[1]], dtype=np.float64).reshape(4, 4)
                break
        assert incl is not None and extr is not None
        ri = rp = None
        for _, lb in frame[5]:
            ls = parse_protobuf(lb)
            if ls[1][0][1] == 1:  # LaserName.TOP == 1
                ri1 = parse_protobuf(ls[2][0][1])
                ri_raw = parse_protobuf(zlib.decompress(ri1[2][0][1]))[1][0][1]
                rp_raw = parse_protobuf(zlib.decompress(ri1[4][0][1]))[1][0][1]
                ri = np.frombuffer(ri_raw, dtype="<f4").reshape(64, 2650, 4).astype(np.float64)
                rp = np.frombuffer(rp_raw, dtype="<f4").reshape(64, 2650, 6).astype(np.float64)
                break
        assert ri is not None and rp is not None
        mask = ri[:, :, 0] > 0.0
        w_cols = ri.shape[1]
        az_corr = np.arctan2(extr[1, 0], extr[0, 0])
        ratios = (np.arange(w_cols, 0, -1, dtype=np.float64) - 0.5) / w_cols
        azimuth = (ratios * 2.0 - 1.0) * np.pi - az_corr
        rng = ri[:, :, 0]
        x = (np.cos(azimuth)[None, :] * np.cos(incl)[:, None] * rng)[mask]
        y = (np.sin(azimuth)[None, :] * np.cos(incl)[:, None] * rng)[mask]
        z = (np.sin(incl)[:, None] * rng)[mask]
        veh_raw = apply_aff_left(extr, x, y, z)
        rp_m = rp[mask]
        r_pix = rot_from_rpy(rp_m[:, 0], rp_m[:, 1], rp_m[:, 2])
        m_pix = np.zeros((len(x), 4, 4), dtype=np.float64)
        m_pix[:, :3, :3] = r_pix
        m_pix[:, :3, 3] = rp_m[:, 3:6]
        m_pix[:, 3, 3] = 1.0
        w_inst = apply_aff_left(m_pix, veh_raw[:, 0], veh_raw[:, 1], veh_raw[:, 2])
        w_inst1 = np.concatenate([w_inst, np.ones((len(w_inst), 1), dtype=np.float64)], axis=-1)
        veh_mc = np.linalg.solve(pose, w_inst1.T).T[:, :3]
        world = apply_aff_left(pose, veh_mc[:, 0], veh_mc[:, 1], veh_mc[:, 2])
        return veh_mc, world, pose, ts_us

    def knn2_3d(queries: np.ndarray, refs: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        """Exact 2-nearest-neighbor search using scipy cKDTree when available, else sorted X-band sweep."""
        try:
            from scipy.spatial import cKDTree  # type: ignore

            d, idx = cKDTree(refs).query(queries, k=2)
            return np.asarray(d, dtype=np.float64), np.asarray(idx, dtype=np.int64)
        except ImportError:
            order = np.argsort(refs[:, 0])
            rx = refs[order, 0]
            r_sorted = refs[order]
            n_q = len(queries)
            d_out = np.full((n_q, 2), np.inf, dtype=np.float64)
            i_out = np.full((n_q, 2), -1, dtype=np.int64)
            # Every point within 50 mm (and its second neighbor for distinctness check up to 62.5 mm)
            # is tested exactly; widen band if fewer than 2 points lie within 0.25 m.
            for band in (0.25, 2.0, 1000.0):
                todo = np.where(np.isinf(d_out[:, 1]))[0]
                if len(todo) == 0:
                    break
                qx = queries[todo, 0]
                lo_i = np.searchsorted(rx, qx - band, side="left")
                hi_i = np.searchsorted(rx, qx + band, side="right")
                for qi, l_idx, h_idx in zip(todo, lo_i, hi_i):
                    if h_idx - l_idx < 2:
                        continue
                    sub = r_sorted[l_idx:h_idx]
                    d2 = np.sum((sub - queries[qi]) ** 2, axis=1)
                    two = np.argpartition(d2, 1)[:2]
                    if d2[two[1]] < d2[two[0]]:
                        two = two[::-1]
                    d1 = math.sqrt(float(d2[two[0]]))
                    d2_val = math.sqrt(float(d2[two[1]]))
                    if d2_val <= band:
                        d_out[qi] = (d1, d2_val)
                        i_out[qi] = (order[l_idx + two[0]], order[l_idx + two[1]])
            return d_out, i_out

    recs = read_tfrecords(tfrecord_path)
    v0, w0, g0, ts0 = decode_top_scan(recs[0])
    v1, w1, g1, ts1 = decode_top_scan(recs[1])
    assert len(v0) == 148_631 and len(v1) == 148_349
    assert ts1 - ts0 == 100_019

    g1_inv_g0 = np.linalg.solve(g1, g0)
    v0_in_1 = apply_aff_left(g1_inv_g0, v0[:, 0], v0[:, 1], v0[:, 2])
    w0_composed = apply_aff_left(g1, v0_in_1[:, 0], v0_in_1[:, 1], v0_in_1[:, 2])
    max_pose_diff = float(np.max(np.abs(w0 - w0_composed)))
    assert max_pose_diff <= 7.4e-12, f"Direct vs composed world diff exceeded bound: {max_pose_diff}"

    d01, i01 = knn2_3d(v0_in_1, v1)
    d10, i10 = knn2_3d(v1, v0_in_1)
    src_idx = np.arange(len(v0), dtype=np.int64)
    tgt_cand = i01[:, 0]
    recip = (
        (i10[tgt_cand, 0] == src_idx)
        & (d01[:, 0] <= 0.05)
        & (d01[:, 0] < d01[:, 1])
        & (d10[tgt_cand, 0] < d10[tgt_cand, 1])
    )
    mutual50 = int(recip.sum())

    g0_inv_g1 = np.linalg.solve(g0, g1)
    v1_in_0 = apply_aff_left(g0_inv_g1, v1[:, 0], v1[:, 1], v1[:, 2])
    r0_0 = np.hypot(v0[:, 0], v0[:, 1])
    r0_1 = np.hypot(v0_in_1[:, 0], v0_in_1[:, 1])
    r1_1 = np.hypot(v1[tgt_cand, 0], v1[tgt_cand, 1])
    r1_0 = np.hypot(v1_in_0[tgt_cand, 0], v1_in_0[tgt_cand, 1])
    high_mask = (
        recip
        & (5.0 <= r0_0) & (r0_0 <= 50.0)
        & (5.0 <= r0_1) & (r0_1 <= 50.0)
        & (5.0 <= r1_1) & (r1_1 <= 50.0)
        & (5.0 <= r1_0) & (r1_0 <= 50.0)
        & (v0[:, 2] > 0.5)
        & (v1[tgt_cand, 2] > 0.5)
        & (d01[:, 0] < 0.8 * d01[:, 1])
        & (d10[tgt_cand, 0] < 0.8 * d10[tgt_cand, 1])
    )
    high_distinct50 = int(high_mask.sum())

    # Isolation screen in world coordinates: |dX| <= 0.55 m AND ||dYZ||_2 <= 0.11 m
    order_w1x = np.argsort(w1[:, 0])
    w1x_sorted = w1[order_w1x, 0]
    w1_sorted = w1[order_w1x]
    mut_srcs = np.where(recip)[0]
    lo_x = np.searchsorted(w1x_sorted, w0[mut_srcs, 0] - 0.55, side="left")
    hi_x = np.searchsorted(w1x_sorted, w0[mut_srcs, 0] + 0.55, side="right")

    iso_srcs: list[int] = []
    for s, l_i, h_i in zip(mut_srcs, lo_x, hi_x):
        t = int(tgt_cand[s])
        sub_orig = order_w1x[l_i:h_i]
        other = sub_orig != t
        if np.any(other):
            sub_pts = w1_sorted[l_i:h_i][other]
            dyz = np.hypot(sub_pts[:, 1] - w0[s, 1], sub_pts[:, 2] - w0[s, 2])
            if np.any(dyz <= 0.11):
                continue
        iso_srcs.append(int(s))

    isolated = len(iso_srcs)
    isolated_high = sum(int(high_mask[s]) for s in iso_srcs)

    # Whole-target exclusion across all 2,059 x 148,349 = 305,450,591 pairs over [-1/8, 1/4]^2
    src_arr = np.array(iso_srcs, dtype=np.int64)
    checked = int(len(src_arr) * len(w1))
    sy32 = w0[src_arr, 1].astype(np.float32).astype(np.float64)[:, None]
    ty32 = w1[:, 1].astype(np.float32).astype(np.float64)[None, :]
    ii, jj = np.where((sy32 - ty32) ** 2 <= 0.01)
    full_bounds = int(len(ii))
    excluded_by_y = checked - full_bounds

    sx_lo = (w0[src_arr, 0] - 0.125).astype(np.float32).astype(np.float64)
    sx_hi = (w0[src_arr, 0] + 0.25).astype(np.float32).astype(np.float64)
    tx_lo = (w1[:, 0] - 0.125).astype(np.float32).astype(np.float64)
    tx_hi = (w1[:, 0] + 0.25).astype(np.float32).astype(np.float64)
    sz32 = w0[src_arr, 2].astype(np.float32).astype(np.float64)
    tz32 = w1[:, 2].astype(np.float32).astype(np.float64)
    gap_x = np.maximum(0.0, np.maximum(sx_lo[ii] - tx_hi[jj], tx_lo[jj] - sx_hi[ii]))
    dy = sy32[ii, 0] - ty32[0, jj]
    dz = sz32[ii] - tz32[jj]
    surv = np.where(gap_x ** 2 + dy ** 2 + dz ** 2 <= 0.01)[0]
    assert len(surv) == len(src_arr)
    assert np.array_equal(ii[surv], np.arange(len(src_arr)))
    assert np.array_equal(jj[surv], tgt_cand[src_arr])

    screen_computed = {
        "mutual50": mutual50,
        "high_distinct50": high_distinct50,
        "isolated": isolated,
        "isolated_high": isolated_high,
        "checked": checked,
        "full_bounds": full_bounds,
        "excluded_by_Y": excluded_by_y,
    }
    record = json.loads((HERE / "record.json").read_text(encoding="utf-8"))
    assert screen_computed == record["waymo_screen"], (screen_computed, record["waymo_screen"])

    extracted_rows: list[tuple[int, int, int, int, int, int, float]] = []
    for s in iso_srcs:
        t = int(tgt_cand[s])
        in_b = int(high_mask[s])
        ax = int(round(float(w0[s, 0]) * (1 << 38)))
        bx = int(round(float(w1[t, 0]) * (1 << 38)))
        kp = ax // P
        a_t = ax - kp * P
        b_t = bx - kp * P
        fy0 = Fraction(float(np.float32(w0[s, 1])))
        fz0 = Fraction(float(np.float32(w0[s, 2])))
        fy1 = Fraction(float(np.float32(w1[t, 1])))
        fz1 = Fraction(float(np.float32(w1[t, 2])))
        rem = Fraction(1, 100) - (fy0 - fy1) ** 2 - (fz0 - fz1) ** 2
        m_val = math.isqrt(int(rem * (512 * 512)))
        extracted_rows.append((s, t, in_b, a_t, b_t, m_val, float(d01[s, 0])))

    bundled = list(csv.DictReader((HERE / "queries.csv").open("r", encoding="utf-8", newline="")))
    assert len(extracted_rows) == len(bundled) == 2059
    max_tick_ulp = 0
    for (s, t, in_b, a_t, b_t, m_val, dist), ref in zip(extracted_rows, bundled):
        assert (s, t, in_b, m_val) == (int(ref["source"]), int(ref["target"]), int(ref["in_B"]), int(ref["m"]))
        ulp = max(abs(a_t - int(ref["a_ticks"])), abs(b_t - int(ref["b_ticks"])))
        max_tick_ulp = max(max_tick_ulp, ulp)
        assert ulp <= 1, f"Tick difference exceeded 1 binary64 ULP on {s}->{t}: {ulp}"
        assert abs(dist - float(ref["base_distance_m"])) <= 1e-10

    if write_csv is not None:
        with write_csv.open("w", encoding="utf-8", newline="\n") as fh:
            writer = csv.writer(fh, lineterminator="\n")
            writer.writerow(["source", "target", "in_B", "a_ticks", "b_ticks", "m", "base_distance_m"])
            for row in extracted_rows:
                writer.writerow(row)

    print(
        f"PASS raw Waymo TFRecord extraction & exclusion: screen={screen_computed}, "
        f"all 2,059 query pairs/flags/gates exact (max binary64 pose ULP={max_tick_ulp} tick)"
    )


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tfrecord", type=Path, help="Path to Waymo two_frame.tfrecord")
    ap.add_argument("--write", type=Path, help="Optional output path to write extracted queries CSV")
    ap.add_argument("--verify-bundled", action="store_true", help="Verify bundled queries.csv against record.json")
    args = ap.parse_args()

    if args.tfrecord is not None:
        run_tfrecord_extraction(args.tfrecord, write_csv=args.write)
    else:
        verify_bundled()


if __name__ == "__main__":
    main()
