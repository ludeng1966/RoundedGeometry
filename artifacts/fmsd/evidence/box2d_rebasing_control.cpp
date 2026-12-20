#include "box2d/b2_dynamic_tree.h"
#include <cmath>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <vector>
#include <cassert>

struct ExactIdHit {
    int target_id = -1;
    bool seen = false;
    bool QueryCallback(int proxyId) {
        if (proxyId == target_id) {
            seen = true;
            return false;
        }
        return true;
    }
};

int main() {
    const int stride = 512;
    std::ofstream out("box2d_rebasing_control.csv");
    out << "scale,tolerance,g0_global_noshift,g1_global_born_then_shift,g2_local_born_roundtrip_shift,g3_local_active_reanchor,shifts\n"
        << std::setprecision(15);

    for (int scale : {1536, 49152, 98304}) {
        for (double tol : {double(b2_linearSlop), 0.00005}) {
            int bad0 = 0, bad1 = 0, bad2 = 0, bad3 = 0;
            int moves3 = 0;

            // G0: Archived un-reanchored baseline (global float proxy, no ShiftOrigin)
            {
                b2DynamicTree tree;
                for (int t = 0; t < 10000; ++t) {
                    double x = double(scale) * (t + 1) / 10000.0;
                    int id = tree.CreateProxy({{float(x), 0.f}, {float(x), 1.f}}, nullptr);
                    double bound = x + double(b2_aabbExtension);
                    bool wrong = false;
                    for (int side : {-1, 1}) {
                        float z = float(bound + side * tol);
                        ExactIdHit h{id, false};
                        tree.Query(&h, {{z, 0.f}, {z, 1.f}});
                        wrong |= (h.seen != (side < 0));
                    }
                    bad0 += wrong;
                    tree.DestroyProxy(id);
                }
            }

            // G1: Historical proxy born in global float coordinates, kept live in tree,
            // then shifted back to local [0, stride) via ShiftOrigin({base, 0}) before local query.
            {
                b2DynamicTree tree;
                for (int t = 0; t < 10000; ++t) {
                    double x = double(scale) * (t + 1) / 10000.0;
                    int base = int(std::floor(x / stride)) * stride;
                    if (base >= scale && x == double(scale)) base = scale - stride;
                    base = int(std::floor(x / stride)) * stride;
                    int id = tree.CreateProxy({{float(x), 0.f}, {float(x), 1.f}}, nullptr);
                    if (base > 0) {
                        tree.ShiftOrigin({float(base), 0.f});
                    }
                    double r = x - base;
                    double bound = r + double(b2_aabbExtension);
                    bool wrong = false;
                    for (int side : {-1, 1}) {
                        float z = float(bound + side * tol);
                        ExactIdHit h{id, false};
                        tree.Query(&h, {{z, 0.f}, {z, 1.f}});
                        wrong |= (h.seen != (side < 0));
                    }
                    bad1 += wrong;
                    tree.DestroyProxy(id);
                }
            }

            // G2: Proxy born in clean local [0, stride) coordinates, kept LIVE in b2DynamicTree
            // while camera advances across all remaining 512m pages to `scale` via incremental
            // ShiftOrigin({512, 0}) and shifts back to the proxy's own page `base_t` to query!
            {
                b2DynamicTree tree;
                std::vector<int> ids(10000, -1);
                std::vector<int> bases(10000, 0);
                std::vector<double> xs(10000, 0.0);
                int cur_base = 0;
                for (int t = 0; t < 10000; ++t) {
                    double x = double(scale) * (t + 1) / 10000.0;
                    while (x >= cur_base + stride) {
                        tree.ShiftOrigin({float(stride), 0.f});
                        cur_base += stride;
                    }
                    xs[t] = x;
                    bases[t] = cur_base;
                    double r = x - cur_base;
                    ids[t] = tree.CreateProxy({{float(r), 0.f}, {float(r), 1.f}}, nullptr);
                }
                // Now shift back page-by-page from cur_base down to 0, querying each live historical proxy
                // when the tree origin returns to its birth page base_t!
                for (int t = 9999; t >= 0; --t) {
                    while (cur_base > bases[t]) {
                        tree.ShiftOrigin({float(-stride), 0.f});
                        cur_base -= stride;
                    }
                    assert(cur_base == bases[t]);
                    double r = xs[t] - cur_base;
                    double bound = r + double(b2_aabbExtension);
                    bool wrong = false;
                    for (int side : {-1, 1}) {
                        float z = float(bound + side * tol);
                        ExactIdHit h{ids[t], false};
                        tree.Query(&h, {{z, 0.f}, {z, 1.f}});
                        wrong |= (h.seen != (side < 0));
                    }
                    bad2 += wrong;
                }
            }

            // G3: Archived repair (co-moving / active-page local re-anchoring from double world coord)
            {
                b2DynamicTree tree;
                int base = 0;
                for (int t = 0; t < 10000; ++t) {
                    double x = double(scale) * (t + 1) / 10000.0;
                    if (x >= base + stride) {
                        int sentinel = tree.CreateProxy({{float(stride), 0.f}, {float(stride), 1.f}}, nullptr);
                        tree.ShiftOrigin({float(stride), 0.f});
                        base += stride;
                        moves3++;
                        ExactIdHit h{sentinel, false};
                        tree.Query(&h, {{0.f, 0.f}, {0.f, 1.f}});
                        assert(h.seen);
                        tree.DestroyProxy(sentinel);
                    }
                    double r = x - base;
                    int id = tree.CreateProxy({{float(r), 0.f}, {float(r), 1.f}}, nullptr);
                    double bound = r + double(b2_aabbExtension);
                    bool wrong = false;
                    for (int side : {-1, 1}) {
                        float z = float(bound + side * tol);
                        ExactIdHit h{id, false};
                        tree.Query(&h, {{z, 0.f}, {z, 1.f}});
                        wrong |= (h.seen != (side < 0));
                    }
                    bad3 += wrong;
                    tree.DestroyProxy(id);
                }
            }

            out << scale << ',' << tol << ',' << bad0 << ',' << bad1 << ',' << bad2 << ',' << bad3 << ',' << moves3 << '\n';
            std::cout << "scale=" << scale << " tol=" << tol
                      << " G0=" << bad0 << " G1_global_then_shift=" << bad1
                      << " G2_local_born_roundtrip_shift=" << bad2
                      << " G3_local_reanchor=" << bad3
                      << " shifts=" << moves3 << "\n";
        }
    }
    return 0;
}
