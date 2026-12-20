import RN32Proof.Route
namespace RN

def radiusValueD (mantissa : Nat) (exp2 : Int) : Rat := (mantissa : Rat) * (2 : Rat)^exp2

def RadiusEncodingD (text : String) (radius : Rat) :=
  ∃ (digits : String) (exp2 : Int), text = "0x" ++ digits ++ "p" ++ toString exp2 ∧
    (∀ ch ∈ digits.toList, LegalHex ch) ∧ radius = radiusValueD (positional digits.toList) exp2 ∧
    ((digits = "0" ∧ exp2 = 0) ∨ (digits.length = 16 ∧ 2^63 ≤ positional digits.toList ∧
      positional digits.toList < 2^64))

def readRadiusD (text : String) : Option {value : Rat // RadiusEncodingD text value} := do
  let [head,tail] := text.splitOn "p" | none
  let digits := (head.drop 2).toString
  let some exp2 := tail.toInt? | none
  match eq : hexDigits digits.toList 0 with
  | none => none
  | some mantissa =>
    if matched : text = "0x" ++ digits ++ "p" ++ toString exp2 ∧
        ((digits = "0" ∧ exp2 = 0) ∨ (digits.length = 16 ∧ 2^63 ≤ mantissa ∧ mantissa < 2^64)) then
      have val : mantissa = positional digits.toList := by simpa using ((hex_semantics _ _ _).mp eq).2
      return ⟨radiusValueD mantissa exp2,digits,exp2,matched.1,((hex_semantics _ _ _).mp eq).1,
        by rw [val],by rw [← val]; exact matched.2⟩
    else none

def decodeRadiusD (text : String) : Option Rat := (readRadiusD text).map Subtype.val

theorem decodeRadius_soundD {text : String} {radius : Rat} (ok : decodeRadiusD text = some radius) :
    RadiusEncodingD text radius := by
  unfold decodeRadiusD at ok
  cases eq : readRadiusD text with
  | none => rw [eq] at ok; contradiction
  | some val => rw [eq] at ok; cases ok; exact val.property

def encodeRadiusD (radius : Rat) : Except String String :=
  let text := Route.exact radius
  if decodeRadiusD text = some radius then .ok text else .error "inexact radius"

theorem radius_exactD {radius : Rat} {wire} (ok : encodeRadiusD radius = .ok wire) :
    wire = Route.exact radius ∧ decodeRadiusD wire = some radius ∧ RadiusEncodingD wire radius := by
  simp only [encodeRadiusD] at ok; split at ok
  · rename_i eq; cases ok; exact ⟨rfl,eq,decodeRadius_soundD eq⟩
  · contradiction
end RN
