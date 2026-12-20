import Lake
open Lake DSL
package CriticalLayers where
  version := v!"1.0.0"
require RoundedGeometry from "Baseline"
@[default_target] lean_lib CriticalLayers
