# Waymo displacement test, pp. S10–S12

This folder supplies the finite arithmetic inputs to the two paths and the three rows singled out in the supplement. The scans are the [Waymo Open Dataset two-frame test fixture](https://github.com/waymo-research/waymo-open-dataset/blob/99a4cb3ff07e2fe06c2ce73da001f850f628e45a/src/waymo_open_dataset/v2/perception/compat_v1/testdata/two_frame.tfrecord). The original TFRecord has SHA-256 `e86c801470f1a25c5b6d57e832617ef4689bfc4d2cd9eff0979ae95a02665236`. Obtain it from the linked source under the applicable [Waymo terms](https://waymo.com/open/terms/). This archive omits the TFRecord and point clouds.

## Files

* `queries.csv` represents the 2,059 rows in set A. Selecting rows with `in_B=1` gives the 845 queries in B. Source and target indices are zero-based indices of valid, positive-range TOP first returns in row-major order in their respective scans. The last column records the initial Euclidean distance in the target vehicle frame for selection. The integer columns are sufficient for the rounded guard after target exclusion.
* `period_waymo_all.csv` and `period_waymo_high.csv` list all vertices of one period in meters as rational numbers. The first is the common path for A below the supremum, the second is feasible for B at its maximum. Table S16 pairs consecutive horizontal and vertical legs. The plotted lines are for illustration.
* `record.json` contains the Waymo entries from the two-frame study. The names `waymo_all` and `waymo_high` correspond to A and B. Use `r_m` for the exact radius. The field `trial_m` records a trial before the pin check, so it can exceed the answer. The column order in `trials` is strict, closed, limiting. The component counts in `obstruction_tracks` refer only to the indicated restricting queries and the source-displacement interval between the pins.

## Coordinate and arithmetic conventions

Motion compensation used the per-pixel rotation and translation and the sensor extrinsics. The global coordinates are the vehicle-to-world poses applied to the motion-compensated vehicle points in binary64. For a pose row (w0,w1,w2,w3) the evaluation order was ((w0*x + w1*y) + w2*z) + w3. No additional translation preceded the test. Source and target world X values lie in a single binade of magnitude between 2^14 and 2^15 meters. Their binary64 values are exact multiples of the tick 2^-38 m.

For each pair, remove the same multiple of P = 2^30 ticks from both X values, bringing the source into [0,P). The resulting integers are `a_ticks` and `b_ticks`. The signed difference remains unchanged. The column `m` is the maximum absolute difference of rounded X ranks permitted by the 100 mm gate after rounding Y and Z once. It comes from the original study. The integer transcription introduces no new trial, thresholds or matching rules.

To read the witness tables, use H = 2^29 ticks per rank. Round z/H to the nearest integer with ties to even, including negative arguments. For A take the two one-sided rank limits on each leg at radius 6,782,660,245 ticks. For B take the actual boundary ranks at 6,826,759,550 ticks. Page S12 states the two monotone inequalities. For both sets check pins with the actual boundary ranks. Periodicity reduces the 125 mm displacement to 32 copies of a single period. The diagonal counts instead use 126 exact positions at j/1000 m for j from 0 to 125, with closed disturbances.

The reduced table supports the finite path calculation. Reconstructing the geometric selection or independently checking the whole-target exclusion requires the source scans. These two nested sets share one pair of scans. The controlled test measures no vehicle failure rate and has no instance-specific Lean replay.
