import Lean.Meta.Basic
import Lean.Util.CollectAxioms
import Lean.DeclarationRange
import CriticalLayers
open Lean

/-! Enumerate by *defining module*. This also sees private compiler
lemmas and automatically generated equations outside the namespace. -/

run_meta do
  let env ← getEnv
  let mut count := 0
  for m in env.allImportedModuleNames do
    if (`CriticalLayers).isPrefixOf m then IO.println s!"M|{m}"
  for (name,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let m := env.header.moduleNames[idx]!
      if (`CriticalLayers).isPrefixOf m then
        count := count+1
        let ln := (← findDeclarationRanges? name).map (·.selectionRange.pos.line) |>.getD 0
        let kind := match ci with
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "def"
          | .axiomInfo _ => "axiom"
          | .inductInfo _ => "inductive"
          | .recInfo _ => "rec"
          | .ctorInfo _ => "ctor"
          | .opaqueInfo _ => "opaque"
          | .quotInfo _ => "quot"
        let axs ← Lean.collectAxioms name
        let ax := String.intercalate "," (axs.toList.map toString)
        IO.println s!"D|{m}|{ln}|{kind}|{name}|{name.isInternal}|{ax}"
  IO.println s!"N|{count}"
