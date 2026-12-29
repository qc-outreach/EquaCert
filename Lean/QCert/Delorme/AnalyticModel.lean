import Lean

/-!
The shared interface uses only products, equality, functions and the usual
natural numbers and Booleans. Lean reads the entire Agda field list verbatim.
Only the header changes. The two checkers elaborate and check their own
proofs independently. No Agda theorem is introduced as a Lean axiom.
-/

namespace Delorme

abbrev Carrier := Type
abbrev Same {α : Type} (x y : α) := x = y
abbrev suc := Nat.succ
local notation "ℕ" => Nat

def sharedSource : String := include_str "../../../Agda/Circuit/Delorme/AnalyticModel.agda"

open Lean Elab Command in
run_cmd do
  let [_, fields] := sharedSource.splitOn "record AnalyticModel : Set₁ where\n  field\n"
    | throwError "expected one complete AnalyticModel field block"
  let decl := "structure AnalyticModel where\n" ++ fields
  match Parser.runParserCategory (← getEnv) `command decl with
  | .error msg => throwError "cannot parse AnalyticModel fields: {msg}"
  | .ok cmd => elabCommand cmd

end Delorme
