import IUGregoryCanonicalDeltaWFPartCore
import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Countable.Basic
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

/-- Count only the actual finite bounded syntax, not all external
predicate families. Numerals identify variables at their present
width; the primitive connective tag disambiguates every node. -/
def rosterCode : {n : ℕ}→DeltaFormula n→ℕ
  | _, .equal a b => Nat.pair 0 (Nat.pair a.val b.val)
  | _, .mem a b => Nat.pair 1 (Nat.pair a.val b.val)
  | _, .neg p => Nat.pair 2 (rosterCode p)
  | _, .and p q => Nat.pair 3 (Nat.pair (rosterCode p) (rosterCode q))
  | _, .boundedExists a p => Nat.pair 4 (Nat.pair a.val (rosterCode p))

theorem rosterCode_injective (n : ℕ) : Function.Injective (@rosterCode n) := by
  intro p
  induction p with
  | equal a b =>
    intro q h
    cases q <;> simp only [rosterCode,Nat.pair_eq_pair] at h
    all_goals try omega
    exact congrArg₂ DeltaFormula.equal (Fin.ext h.2.1) (Fin.ext h.2.2)
  | mem a b =>
    intro q h
    cases q <;> simp only [rosterCode,Nat.pair_eq_pair] at h
    all_goals try omega
    exact congrArg₂ DeltaFormula.mem (Fin.ext h.2.1) (Fin.ext h.2.2)
  | neg p ih =>
    intro q h
    cases q <;> simp only [rosterCode,Nat.pair_eq_pair] at h
    all_goals try omega
    exact congrArg DeltaFormula.neg (ih h.2)
  | and p q ihp ihq =>
    intro r h
    cases r <;> simp only [rosterCode,Nat.pair_eq_pair] at h
    all_goals try omega
    exact congrArg₂ DeltaFormula.and (ihp h.2.1) (ihq h.2.2)
  | boundedExists a p ih =>
    intro q h
    cases q <;> simp only [rosterCode,Nat.pair_eq_pair] at h
    all_goals try omega
    exact congrArg₂ DeltaFormula.boundedExists (Fin.ext h.2.1) (ih h.2.2)

instance rosterCountable (n : ℕ) : Countable (DeltaFormula n) :=
  (rosterCode_injective n).countable

end DeltaFormula

end InvariantsUniversality.GregoryFragment
