import IUFixed1082

open IUActualGroundForcing.Membership IU1082.Conventional

namespace Inspect1082

def var (i : Nat) : String := "x" ++ toString i

def showTerm (k : Nat) : Term → String
  | .var i => var (k - (i+1))
  | .pair a b => "⟨" ++ showTerm k a ++ "," ++ showTerm k b ++ "⟩"

def showFormula (k : Nat) : Formula → String
  | .eq a b => showTerm k a ++ " = " ++ showTerm k b
  | .mem a b => showTerm k a ++ " ∈ " ++ showTerm k b
  | .conj a b => "(" ++ showFormula k a ++ " ∧ " ++ showFormula k b ++ ")"
  | .disj a b => "(" ++ showFormula k a ++ " ∨ " ++ showFormula k b ++ ")"
  | .imp a b => "(" ++ showFormula k a ++ " → " ++ showFormula k b ++ ")"
  | .iff a b => "(" ++ showFormula k a ++ " ↔ " ++ showFormula k b ++ ")"
  | .neg a => "¬(" ++ showFormula k a ++ ")"
  | .all a => "(∀ " ++ var k ++ ", " ++ showFormula (k+1) a ++ ")"
  | .ex a => "(∃ " ++ var k ++ ", " ++ showFormula (k+1) a ++ ")"
  | .ball t a => "(∀ " ++ var k ++ " ∈ " ++ showTerm k t ++ ", " ++ showFormula (k+1) a ++ ")"
  | .bex t a => "(∃ " ++ var k ++ " ∈ " ++ showTerm k t ++ ", " ++ showFormula (k+1) a ++ ")"

#eval show IO Unit from do
  for (i, φ) in fixedZFC1082.zipIdx.map Prod.swap do
    IO.println (toString (i+1) ++ "\t" ++ showFormula 0 φ)

end Inspect1082
