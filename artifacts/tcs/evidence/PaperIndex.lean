import RoundedGeometry

/-! R4.7 numbered results. Inspect the exact statements, including
the hypotheses. Coverage limits are listed in FORMALIZATION.zh.md.
Run from the research project with lake env lean ../PaperIndex.lean. -/

-- 1.1
#check Unified.Rails.CountingQueries.stream_queries
#print axioms Unified.Rails.CountingQueries.stream_queries
#check Unified.Rails.CountingQueries.bit_reconstruction
#print axioms Unified.Rails.CountingQueries.bit_reconstruction
#check Unified.Quotients.count_spec
#print axioms Unified.Quotients.count_spec

-- 2.1
#check Rank.ownership
#print axioms Rank.ownership
#check Rank.union
#print axioms Rank.union
#check Rank.metric
#print axioms Rank.metric

-- 2.2
#check Unified.count_equiv
#print axioms Unified.count_equiv
#check Margin.Products.reach_iff
#print axioms Margin.Products.reach_iff
#check Wiring.Rows.grid_chains
#print axioms Wiring.Rows.grid_chains

-- 3.1
#check Wiring.Summary.Graph.partition
#print axioms Wiring.Summary.Graph.partition
#check Wiring.Summary.Graph.joined
#print axioms Wiring.Summary.Graph.joined
#check Wiring.Summary.Graph.associative
#print axioms Wiring.Summary.Graph.associative
#check Wiring.Summary.Graph.count_root
#print axioms Wiring.Summary.Graph.count_root

-- 3.2
#check Wiring.Phase.period
#print axioms Wiring.Phase.period
#check Wiring.Phase.grid_threshold
#print axioms Wiring.Phase.grid_threshold
#check Wiring.Phase.DAG.grid_split
#print axioms Wiring.Phase.DAG.grid_split
#check Wiring.Phase.DAG.next_period
#print axioms Wiring.Phase.DAG.next_period
#check Wiring.Phase.DAG.compress
#print axioms Wiring.Phase.DAG.compress
#check Wiring.Phase.DAG.logarithmic
#print axioms Wiring.Phase.DAG.logarithmic

-- 3.3
#check Wiring.Rows.Template.guards_count
#print axioms Wiring.Rows.Template.guards_count
#check Wiring.Rows.Template.model_size
#print axioms Wiring.Rows.Template.model_size
#check Wiring.Rows.Template.tile_union
#print axioms Wiring.Rows.Template.tile_union
#check Wiring.Rows.Template.exposed_iff
#print axioms Wiring.Rows.Template.exposed_iff
#check Wiring.Rows.Template.physical_lower
#print axioms Wiring.Rows.Template.physical_lower

-- 4.1
#check Wiring.Rows.read_cell
#print axioms Wiring.Rows.read_cell
#check Wiring.Rows.apart
#print axioms Wiring.Rows.apart
#check Wiring.Rows.gray_perm
#print axioms Wiring.Rows.gray_perm

-- 4.2
#check Wiring.Rows.segment_exists
#print axioms Wiring.Rows.segment_exists
#check Wiring.Rows.parallel_slice
#print axioms Wiring.Rows.parallel_slice
#check Wiring.Rows.parallel_geometry
#print axioms Wiring.Rows.parallel_geometry

-- 4.3
#check Wiring.Rows.width_one
#print axioms Wiring.Rows.width_one
#check Wiring.Rows.parallel_witnesses
#print axioms Wiring.Rows.parallel_witnesses
#check Wiring.Rows.Branch.parallel_verifier
#print axioms Wiring.Rows.Branch.parallel_verifier
#check Wiring.Rows.monotone_query
#print axioms Wiring.Rows.monotone_query

-- 5.1
#check Wiring.Rows.flank
#print axioms Wiring.Rows.flank
#check Wiring.Rows.tower_path
#print axioms Wiring.Rows.tower_path
#check Wiring.Rows.end_path
#print axioms Wiring.Rows.end_path
#check Wiring.Rows.contact
#print axioms Wiring.Rows.contact
#check Wiring.Rows.faithful
#print axioms Wiring.Rows.faithful

-- 5.2
#check Wiring.Rows.CNF.mask_offset
#print axioms Wiring.Rows.CNF.mask_offset
#check Wiring.Rows.CNF.serial_geometry
#print axioms Wiring.Rows.CNF.serial_geometry
#check Wiring.Rows.CNF.serial_probe
#print axioms Wiring.Rows.CNF.serial_probe
#check Wiring.Rows.Branch.models_ok
#print axioms Wiring.Rows.Branch.models_ok

-- 5.3
#check Wiring.Rows.CNF.single_query
#print axioms Wiring.Rows.CNF.single_query
#check Wiring.Rows.Circuit.parsimonious
#print axioms Wiring.Rows.Circuit.parsimonious
#check Wiring.Rows.Circuit.circuit_query
#print axioms Wiring.Rows.Circuit.circuit_query

-- 5.4
#check Wiring.Rows.CNF.characteristic
#print axioms Wiring.Rows.CNF.characteristic
#check Wiring.Rows.spp_barrier
#print axioms Wiring.Rows.spp_barrier
#check Wiring.Rows.Branch.circuit_gap
#print axioms Wiring.Rows.Branch.circuit_gap

-- 6.1
#check Wiring.Frame.station_cell
#print axioms Wiring.Frame.station_cell
#check Wiring.Frame.row_hit
#print axioms Wiring.Frame.row_hit
#check Wiring.Frame.words_exact
#print axioms Wiring.Frame.words_exact

-- 6.2
#check Pillar.odd_filter_iff
#print axioms Pillar.odd_filter_iff
#check Pillar.odd_child_unique_parent
#print axioms Pillar.odd_child_unique_parent
#check Wiring.idx_unique
#print axioms Wiring.idx_unique

-- 6.3
#check Wiring.Decoder.matrix
#print axioms Wiring.Decoder.matrix
#check Wiring.matrix_chain
#print axioms Wiring.matrix_chain

-- 6.4
#check Wiring.no_shortcuts
#print axioms Wiring.no_shortcuts
#check Wiring.filled_no_shortcuts
#print axioms Wiring.filled_no_shortcuts
#check Wiring.union_no_shortcuts
#print axioms Wiring.union_no_shortcuts

-- 6.5
#check Wiring.Frame.physical_truth
#print axioms Wiring.Frame.physical_truth
#check Unified.Rails.CountingQueries.stream_queries

-- 6.6
#check Wiring.Frame.physical_counts
#print axioms Wiring.Frame.physical_counts
#check Wiring.Frame.physical_difference
#print axioms Wiring.Frame.physical_difference
#check Wiring.Frame.physical_parity
#print axioms Wiring.Frame.physical_parity

-- 6.7
#check Unified.Quotients.count_spec
#check Unified.Rails.CountingQueries.bit_reconstruction

-- 7.1
#check Margin.Products.thick_products
#print axioms Margin.Products.thick_products
#check Margin.Products.probe_decision
#print axioms Margin.Products.probe_decision
#check Margin.sharp_width
#print axioms Margin.sharp_width

-- 7.2
#check Unified.Rails.exact_closed
#print axioms Unified.Rails.exact_closed
#check Unified.Rails.exact_strict
#print axioms Unified.Rails.exact_strict
#check Unified.Rails.exact_answer
#print axioms Unified.Rails.exact_answer

-- 7.3
#check Unified.Rails.broad_counts
#print axioms Unified.Rails.broad_counts
#check Unified.Rails.uniform_window
#print axioms Unified.Rails.uniform_window

-- 7.4
#check CrossPaper.gap_iff
#print axioms CrossPaper.gap_iff
#check CrossPaper.root_gap_iff
#print axioms CrossPaper.root_gap_iff
#check CrossPaper.unit_gap
#print axioms CrossPaper.unit_gap

-- 7.5
#check Unified.Rails.Endpoint.hardness
#print axioms Unified.Rails.Endpoint.hardness
#check Unified.Rails.Endpoint.upper
#print axioms Unified.Rails.Endpoint.upper
