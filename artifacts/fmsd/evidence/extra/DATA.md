# Inputs, provenance and limits of the engineering comparisons

## Public issue reports

* [Dear ImGui 9271, reported offset](https://github.com/ocornut/imgui/issues/9271#issuecomment-3993476705) supplies a scroll magnitude of 43,529,000. The issue concerns maintaining a table scroll position. The badge and its pointer, guard, strides and phase grid are controlled choices. No claim is made about the reporter's hover outcomes.
* [Dear ImGui 6990](https://github.com/ocornut/imgui/issues/6990) discusses clipping a large list and row-height precision. The tests run the real list clipper on one-item and two-item rows. They do not reconstruct the reporter's tree and table. The 1.91.9b fallback in `ImGuiListClipper_StepInternal` uses the previous line height plus spacing in the large-coordinate branch. The two-item case is intentionally a test of that assumption. It should not be interpreted as a newly diagnosed regression.
* [CloudCompare 232](https://github.com/CloudCompare/CloudCompare/issues/232) and the [explanation about binary STL](https://github.com/CloudCompare/CloudCompare/issues/232#issuecomment-142527444) motivate the coordinate scale and the point at which to subtract the origin. The array of triangles is synthetic. No original mesh, application importer or FBX reader is used.

## Public point clouds

Data source — U.S. Geological Survey, [3D Elevation Program](https://www.usgs.gov/3d-elevation-program), [USGS Lidar on AWS Open Data](https://registry.opendata.aws/usgs-lidar/). The public-domain lidar and corresponding metadata are supplied with attribution. See [Entwine Point Tile format](https://entwine.io/en/latest/entwine-point-tile.html) for the hierarchy. The archived files refer to the following five purposively selected projects. They cover four states and two stored tick sizes. They are not a probability sample. A root tile is a sparse overview and does not represent all returns in the survey. No full survey, field accuracy or population error rate is claimed.

The archive preserves each complete `ept-data/0-0-0-0.laz` and `ept.json` under `usgs/`, using the project identifier as the filename stem. `records/tiles.json` holds the exact source URLs and SHA-256 digests of both files and the decompressed integer triples. The outer SHA256SUMS also covers the gzip containers. The compressed tick stream is the original ordered sequence of little-endian signed 32-bit triples X, Y, Z without a header. The source files supply all offsets and scales.

| Project identifier | Tick | Points |
| --- | --- | ---: |
| IA_FullState | cm | 34,923 |
| LA_CoastalLouisiana_1_2020 | cm | 7,012 |
| MN_CentralMissRiver_6_B22 | cm | 6,394 |
| MN_GoodhueCo_1_2020 | mm | 8,559 |
| WA_DNR_3DEP_Processing_1_2019 | cm | 17,612 |

Each axis uses the tile's LAS header offset in metres, verified to be an integer, and the stored scale interpreted as its specified decimal tick. If that tick is 1/D, the gold index is `(raw + D*offset)*k // D` including for negative coordinates. There is no reprojection. Only the horizontal CRS is identified as EPSG:3857. The millimetre test and the separate k=10 test extend the experiments beyond the centimetre conditions of the paper.

## Earlier experimental sources

* The pinned Stage 13 PDAL 2.8.4 example, `1.2-with-color.las`, matches `../data/cloud.las` byte for byte. Its SHA-256 is `1d3e00eae856bffa6e55778dbfc05bdedc992504c64dbf366d5fd2eb6489ee45`.
* All eleven Dear ImGui source, header and license files used here matched the pinned Stage 13 archive `imgui-1.91.9b.tar.gz` with SHA-256 `8e1bbc76c71d74fef2fb85db7e7ca8eba13d6a86623c54992b60162db554ffdb`. The license accompanies the implementation under `../gui/imgui-1.91.9b/`.
* The two paired query files, three complete quotients, five-dimensional barrier certificate and `cross_gui.cpp` were compared byte for byte to the Stage 22 FMSD archive. The additional phase driver adapts that cross-page driver, leaving Dear ImGui unchanged. The new experiments reuse the article's current Lean checker. Its source is bundled in `../lean/`.

The per-frame masks, per-configuration ranges, per-instance partitions, mutation protocol and cloud results are deterministic. Counts are descriptive. Running the badge and clipper needs no network service or graphical display.
