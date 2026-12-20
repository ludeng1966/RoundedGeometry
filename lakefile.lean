import Lake
open Lake DSL

package RoundedGeometry where
  version := v!"2.3.0"

lean_lib GeometryCore where
  roots := #[
    `GeometryCore.Arcs, `GeometryCore.Cubes, `GeometryCore.Paths
  ]

lean_lib RN32Proof where
  roots := #[
    `RN32Proof
  ]

lean_lib RoundedGuards where
  srcDir := "RoundedGuards"
  roots := #[
    `ActiveBlocks, `ArrayLayout, `BandContacts, `BlockIndex, `BooleanReading,
    `ClippedCells, `ColumnPaths, `ComponentCount, `ContactChains, `DecodeWords,
    `DualRailCount, `EightRows, `EndLayout, `EndValues, `Erosion,
    `Evaluation, `ExpandedRows, `FacetPaths, `FalseCut, `FastWords,
    `FullDecoder, `GenerateWords, `Horizontal, `LinkContacts, `MatrixRows,
    `NoShortcuts, `ParityReadout, `PhaseRead, `PhysicalGrid, `PhysicalReduction,
    `PostContacts, `PostGeometry, `PostPaths, `Precision, `Products,
    `QuantifierPillars, `RankGraph, `RankParity, `RankReduction, `RankUnits,
    `RankWords, `Reader, `RealAxis, `RealWords, `Reduction,
    `RootCount, `RootProbes, `RoundedGuards, `ScaleFrame, `SharpWidth,
    `ShiftFormat, `Slice, `StationRead, `ThreeAxes, `TrueWalk,
    `Vertical, `Walk, `WallTests, `WordRules, `WordSize
  ]

lean_lib Unified where
  roots := #[
    `Unified
  ]

@[default_target] lean_lib RoundedGeometry where
  roots := #[
    `RoundedGeometry
  ]

-- FMSD console adapters
@[default_target] lean_exe rn32_dag_checker where
  srcDir := "cli"
  root := `Main

@[default_target] lean_exe rn32_margin_checker where
  srcDir := "cli"
  root := `MarginMain

@[default_target] lean_exe rn32_fiber_checker where
  srcDir := "cli"
  root := `CoupledMain

@[default_target] lean_exe rn32_reference where
  srcDir := "cli"
  root := `ReferenceMain

-- TCS console adapter
@[default_target] lean_exe guard_words where
  srcDir := "cli"
  root := `EmitMain

-- Unified console adapter
@[default_target] lean_exe rounded_reference where
  srcDir := "cli"
  root := `RoundedMain
