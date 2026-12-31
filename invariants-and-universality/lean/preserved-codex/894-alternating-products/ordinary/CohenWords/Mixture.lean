import CohenWords.Bernoulli
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}

variable {η : ℝ} {off : Finset (Bin k)} {i : Bin k}

theorem cost_sum (p : (Bin k → Bool) → Prop) (η : ℝ) (r : ℕ) (x : Tape) :
    (∑ H, (if p H then weight η H else 0) * cost r x H) =
      ∑ a, chance η (fun H => p H ∧ H a = true) * fairHaar.real (Atom r x a) := by
  unfold cost chance
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro H _
  by_cases u : p H <;> by_cases e : H a = true <;> simp [u,e]

theorem first_cost (s : i ∉ off) (u : 0 ≤ η) (v : η ≤ 1) (r : ℕ) (x : Tape) :
    (∑ H, (if first off i H then weight η H else 0) * cost r x H) ≤
      chance η (first off i) * (fairHaar.real (Atom r x i) + η) := by
  let c := chance η (first off i)
  have t : 0 ≤ c := by
    unfold c
    rw [first_prob s]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr v) _) u
  rw [cost_sum]
  calc
    _ ≤ ∑ a, ((if i = a then c * fairHaar.real (Atom r x a) else 0) +
          (c * η) * fairHaar.real (Atom r x a)) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases e : i = a
        · subst a
          have z : (fun H => first off i H ∧ H i = true) = first off i := by
            funext H
            exact propext (and_iff_left_of_imp fun d => d.2 i (by simp))
          rw [z,ite_eq_left rfl]
          exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg t u) measureReal_nonneg)
        rw [ite_eq_right e,zero_add]
        apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
        unfold c
        rw [first_prob s]
        exact another s e u v
    _ = c * fairHaar.real (Atom r x i) + c * η * (∑ a : Bin k, fairHaar.real (Atom r x a)) := by
        rw [Finset.sum_add_distrib,Fintype.sum_ite_eq,Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_of_le_one_right (mul_nonneg t u) (atom_total _ _ _))

/-- Finite Markov step at the first selected bin. The inequality is in
joint mass form and remains valid even for zero-probability branches. -/
theorem first_loss (s : i ∉ off) (u : 0 ≤ η) (v : η ≤ 1) (r : ℕ) (x : Tape) (b : ℝ) :
    chance η (fun H => first off i H ∧ b ≤ cost r x H) * b ≤
      chance η (first off i) * (fairHaar.real (Atom r x i) + η) := by
  apply le_trans _ (first_cost s u v r x)
  unfold chance
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro H _
  have t := weight_ge u v H
  have n : 0 ≤ cost r x H :=
    Finset.sum_nonneg fun _ _ => ite_nonneg measureReal_nonneg le_rfl
  by_cases p : first off i H
  · by_cases q : b ≤ cost r x H
    · simpa only [p,q,true_and,ite_true] using mul_le_mul_of_nonneg_left q t
    simp only [p,q,true_and,ite_false,ite_true,zero_mul]
    exact mul_nonneg t n
  simp [p]

end CohenWords
