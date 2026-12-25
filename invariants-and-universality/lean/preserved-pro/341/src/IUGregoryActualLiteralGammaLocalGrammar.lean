import IUGregoryActualAnalyticLiteralAddressDigit

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

abbrev PackedLiteralGammaFormula := Σ n,Formula n

/-- Literal one-step formula address. Out-of-arity children are
absent, not replaced by a different logical formula. -/
def literalGammaChild : PackedLiteralGammaFormula→ℕ→Option PackedLiteralGammaFormula
  | ⟨_,.equal _ _⟩,_=>none
  | ⟨_,.relation _ _⟩,_=>none
  | ⟨n,.neg p⟩,i=>if i=0 then some ⟨n,p⟩ else none
  | ⟨n,.existsOne p⟩,i=>if i=0 then some ⟨n+1,p⟩ else none
  | ⟨n,.conjunction p⟩,i=>some ⟨n,p i⟩

def literalGammaAt : PackedLiteralGammaFormula→List ℕ→Option PackedLiteralGammaFormula
  | p,[]=>some p
  | p,i::w=> (literalGammaChild p i).bind (fun q=>literalGammaAt q w)

theorem literalGammaAt_append (p : PackedLiteralGammaFormula) (u v : List ℕ) :
    literalGammaAt p (u++v)=(literalGammaAt p u).bind (fun n=>literalGammaAt n v) := by
  induction u generalizing p with
  | nil => rfl
  | cons i u ih =>
    cases h : literalGammaChild p i with
    | none => simp only [List.cons_append,literalGammaAt,h,Option.bind]
    | some q =>
      simp only [List.cons_append,literalGammaAt,h,Option.bind,ih q]

theorem literalGammaAt_snoc (p q : PackedLiteralGammaFormula) (u : List ℕ) (i : ℕ)
    (h : literalGammaAt p u=some q) :
    literalGammaAt p (u++[i])=literalGammaChild q i := by
  rw [literalGammaAt_append,h]
  change literalGammaAt q [i]=literalGammaChild q i
  cases h : literalGammaChild q i <;> simp only [literalGammaAt,h,Option.bind]

/-- This is exactly the preexisting literal numeral address lens.
The external finite-address grammar is linked to the actual
set-formula constructors; it is not an arbitrary parser output. -/
theorem Formula.addressDigit_eq_literalGammaAt {n : ℕ} (p : Formula n) (w : List ℕ) :
    addressDigit w p=match literalGammaAt ⟨n,p⟩ w with
      | none=>0
      | some q=>syntaxNodeDigit q.2 := by
  induction w generalizing n p with
  | nil => rfl
  | cons i w ih =>
    cases p with
    | equal a b => rfl
    | relation l args => rfl
    | neg q =>
      by_cases zi : i=0
      · simpa only [addressDigit,literalGammaAt,literalGammaChild,ite_eq_left zi,Option.bind]
          using ih q
      · simp only [addressDigit,literalGammaAt,literalGammaChild,ite_eq_right zi,Option.bind]
    | conjunction ps =>
      simpa only [addressDigit,literalGammaAt,literalGammaChild,Option.bind] using ih (ps i)
    | existsOne q =>
      by_cases zi : i=0
      · simpa only [addressDigit,literalGammaAt,literalGammaChild,ite_eq_left zi,Option.bind]
          using ih q
      · simp only [addressDigit,literalGammaAt,literalGammaChild,ite_eq_right zi,Option.bind]

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.Formula.addressDigit_eq_literalGammaAt
