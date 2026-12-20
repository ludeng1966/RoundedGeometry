import RN32Proof.Radius
namespace RN
structure CLIOutput where
  result : Result
  radius : Option String

def CLIOutput.render (out : CLIOutput) : String :=
  let result := out.result
  s!"{result.totalComponents} {result.sameTotal.toNat}\n{result.openComponents} {result.sameOpen.toNat}\n" ++
    match out.radius with
    | none => ""
    | some wire => "radius " ++ wire ++ "\n"

def RequestedD (s : Stmt) (request : Option (Bool × String)) (line : Option String) : Prop :=
  match request with
  | none => line = none
  | some (mode,text) => ∃ radius wire, line = some wire ∧ Route.RouteOK s mode text radius ∧
      wire = Route.exact radius ∧ decodeRadiusD wire = some radius ∧ RadiusEncodingD wire radius

def checkRequestD (s : Stmt) (result : Result) (request : Option (Bool × String)) :
    Except String {line : Option String // RequestedD s request line} :=
  match request with
  | none => .ok ⟨none,rfl⟩
  | some (mode,text) => do
    unless (if mode then result.sameOpen else result.sameTotal) do throw "unreachable"
    let radius ← Route.route s mode text
    match printed : encodeRadiusD radius.val with
    | .error msg => throw msg
    | .ok wire => return ⟨some wire,radius.val,wire,rfl,radius.property,radius_exactD printed⟩

def verifyCLI (stmt dag : String) (routeReq : Option (Bool × String)) : Except String CLIOutput :=
  match checkDAGPure stmt dag with
  | .error msg => .error msg
  | .ok result =>
    match parseAll statement stmt with
    | .error msg => .error msg
    | .ok input => (checkRequestD input result routeReq).map fun line => ⟨result,line.val⟩

theorem verifyCLI_refinesD {stmt dag : String} {request out} (ok : verifyCLI stmt dag request = .ok out) :
    checkDAGPure stmt dag = .ok out.result ∧ ∃ input, parseAll statement stmt = .ok input ∧
      RequestedD input request out.radius := by
  unfold verifyCLI at ok
  split at ok
  · contradiction
  · rename_i result graph
    split at ok
    · contradiction
    · rename_i input parsed
      cases eq : checkRequestD input result request with
      | error => rw [eq] at ok; contradiction
      | ok line => rw [eq] at ok; cases ok; exact ⟨graph,input,parsed,line.property⟩
end RN
