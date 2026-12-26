import IUYuEvaluationRecords

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

variable {O : Set (ℕ →. ℕ)} {x : Tape} {t e i v : ℕ → ℕ}
local notation "R" => ActualTotalRecursiveIn
theorem projL (h : R O t) : R O (fun k => (t k).unpair.1) := .comp .left h
theorem projR (h : R O t) : R O (fun k => (t k).unpair.2) := .comp .right h
theorem lookup (h : R (tapeOracle x) t) : R (tapeOracle x) (fun k => tapeNat x (t k)) :=
  .comp (ActualTuringLe.refl x) h

theorem check_row (ht : R O t) (he : R O e) (hi : R O i) (hv : R O v) :
    Check O (fun k => row (t k) (e k) (i k) (v k)) :=
  bit ht (.pair he (.pair hi hv))

macro "numeric_steps" : tactic => `(tactic|
  repeat' first
    | assumption
    | apply Check.and
    | apply Check.or
    | apply Check.imp
    | apply Check.ex
    | apply Check.all
    | apply check_row
    | apply Check.eq
    | apply Check.lt
    | apply projL
    | apply projR
    | apply lookup
    | apply ActualTotalRecursiveIn.const
    | apply ActualTotalRecursiveIn.pair
    | apply ActualTotalRecursiveIn.sum
    | apply ActualTotalRecursiveIn.diff
    | exact ActualTotalRecursiveIn.id)

set_option maxHeartbeats 2000000 in
theorem check_rule (ht : R (tapeOracle x) t) (he : R (tapeOracle x) e)
    (hi : R (tapeOracle x) i) (hv : R (tapeOracle x) v) :
    Check (tapeOracle x) (fun k => rule x (t k) (e k) (i k) (v k)) := by
  unfold rule
  dsimp only
  numeric_steps
  all_goals first
    | exact ht.comp .left
    | exact he.comp .left
    | exact hi.comp .left
    | exact hv.comp .left
    | exact ht.comp (.comp .left .left)
    | exact he.comp (.comp .left .left)
    | exact hi.comp (.comp .left .left)

theorem check_valid (ht : R (tapeOracle x) t) :
    Check (tapeOracle x) (fun k => Valid x (t k)) := by
  let F (k z : ℕ) := row (t k) z.unpair.1 z.unpair.2.unpair.1 z.unpair.2.unpair.2 →
    rule x (t k) z.unpair.1 z.unpair.2.unpair.1 z.unpair.2.unpair.2
  have h : Check (tapeOracle x) (fun p => F p.unpair.1 p.unpair.2) :=
    .imp (check_row (ht.comp .left) (projL .right) (projL (projR .right)) (projR (projR .right)))
      (check_rule (ht.comp .left) (projL .right) (projL (projR .right)) (projR (projR .right)))
  apply (Check.all (F:=F) ht h).congr
  intro k
  constructor
  · intro g a b c r
    have u := g (Nat.pair a (Nat.pair b c)) (bit_bound r)
    simp only [F,Nat.unpair_pair] at u
    exact u r
  · exact fun g z _ => g _ _ _

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
