# Theorem map for the counting paper

The input to the reduction is a `Wiring.Formula`. It has a nonempty prefix with an outer existential quantifier, an even number of clauses of at least two, three literal positions per clause and in-scope variables. The Boolean evaluation and geometric realization both start from that typed input.

| Result | Lean declaration | Scope |
|---|---|---|
| Numeric ranks | [Rank.encoding, Rank.ownership and Rank.metric](RankParity.lean) | Signed finite ranks, exact midpoint ownership, binade boundaries and distance comparisons. |
| Local wiring | [Pillar.odd_filter_iff and Pillar.odd_child_unique_parent](QuantifierPillars.lean), [EightRows.translation_gap](EightRows.lean) | Local level and row constraints. |
| Components | [Wiring.Count.transport and Wiring.Count.unique](ComponentCount.lean) | Component representatives are unique in count, with transport along a map preserving and covering classes. |
| Emission and decoding | [Wiring.Frame.words_good](GenerateWords.lean), [Wiring.Frame.words_length](WordSize.lean), [Wiring.Frame.words_exact and Wiring.Frame.both_exact](RankReduction.lean) | The actual interval lists satisfy format bounds and realize the intended cells, including the changed and paired instances. |
| Global reduction in ranks | [Wiring.Frame.rank_truth, Wiring.Frame.rank_counts and Wiring.Frame.rank_parity_read](RankReduction.lean) | Probe connectivity, the count relation for the original and filled instances, and the paired parity readout. |
| Real cells | [Wiring.Frame.physical_grid](RealWords.lean), [Wiring.Frame.grid_chains](PhysicalGrid.lean) | Real inputs, clipping, wall ownership and geometric chain conditions. |
| Geometric transfer | [Margin.Products.thick_products and Margin.Products.probe_decision](FacetPaths.lean), [Margin.sharp_width](SharpWidth.lean) | With the regularity, contact and chain hypotheses, widths strictly greater than twice the radius suffice. A closed cube witnesses the equality obstruction at positive radius. |
| Real reduction | [Wiring.Frame.physical_truth, Wiring.Frame.physical_counts and Wiring.Frame.physical_parity](PhysicalReduction.lean) | A linearly ordered field with the least-upper-bound property is used when continuous components are identified. Erosion is applied to the union. |
| Uniformity and size | [Wiring.Frame.fixed_radius and Wiring.Frame.encoding_bounds](Reduction.lean) | A shift uniform over normalized formulas for a prescribed nonnegative radius. Explicit precision, exponent and output-length bounds. |
| Executable evaluation | [Wiring.evaluate_iff](Evaluation.lean) | The recursive Boolean evaluator agrees with the formula semantics. |
| Faster generation | [Wiring.Frame.batch_eq](FastWords.lean) | One list construction followed by filling and vertical translation produces exactly the same three lists in the same order, with all multiplicities preserved. |

The global geometric equivalence and the size inequalities are formalized. The Python preprocessing, text parser, output formatting and general Turing-machine time and space bounds are outside those proofs. The full list of 103 audited declarations is in [Audit.lean](Audit.lean).
