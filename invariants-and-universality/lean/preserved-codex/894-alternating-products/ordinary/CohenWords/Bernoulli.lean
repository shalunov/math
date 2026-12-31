import CohenWords.Atoms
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

variable {I : Type} [Fintype I] [DecidableEq I] {η : ℝ}

def toss (η : ℝ) (b : Bool) := if b then η else 1 - η
def weight (η : ℝ) (H : I → Bool) := ∏ i, toss η (H i)
def locks (off on : Finset I) (H : I → Bool) :=
  (∀ i ∈ off, H i = false) ∧ (∀ i ∈ on, H i = true)

def chance (η : ℝ) (p : (I → Bool) → Prop) :=
  ∑ H, if p H then weight η H else 0

omit [DecidableEq I] in
theorem weight_ge (u : 0 ≤ η) (v : η ≤ 1) (H : I → Bool) : 0 ≤ weight η H :=
  Finset.prod_nonneg fun _ _ => by unfold toss;split;exact u;exact sub_nonneg.mpr v

theorem lock_prob (off on : Finset I) (g : Disjoint off on) (η : ℝ) :
    chance η (locks off on) = (1-η)^off.card * η^on.card := by
  let ok (i : I) (b : Bool) := (i ∈ off → b = false) ∧ (i ∈ on → b = true)
  let p (i : I) (b : Bool) := if ok i b then toss η b else 0
  have a (H : I → Bool) :
      (if locks off on H then weight η H else 0) = ∏ i, p i (H i) := by
    split
    · rename_i h
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (show ok i (H i) from ⟨h.1 i,h.2 i⟩)).symm
    rename_i h
    obtain ⟨i,b⟩ : ∃ i, ¬ ok i (H i) := by
      by_contra! t
      exact h ⟨fun j => (t j).1,fun j => (t j).2⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [p,b])).symm
  have b (i : I) : (∑ j : Bool, p i j) =
      (if i ∈ off then 1-η else 1) * (if i ∈ on then η else 1) := by
    by_cases t : i ∈ off
    · have r : i ∉ on := Finset.disjoint_left.mp g t
      simp [p,ok,t,r,toss]
    by_cases s : i ∈ on <;> simp [t,s,p,ok,toss]
  unfold chance
  simp_rw [a]
  rw [← Fintype.prod_sum p]
  simp_rw [b]
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,← Finset.prod_filter]
  simp

theorem weight_one (η : ℝ) : (∑ H : I → Bool, weight η H) = 1 := by
  simpa [chance,locks] using lock_prob (∅ : Finset I) ∅ (by simp) η

theorem miss_prob {N : ℕ} {b : Fin N → I} (h : Function.Injective b) (η : ℝ) :
    chance η (fun H => ∀ i, H (b i) = false) = (1-η)^N := by
  let O := Finset.univ.image b
  have e : (fun H : I → Bool => ∀ i, H (b i) = false) = locks O ∅ := by
    funext H; simp [locks,O]
  rw [e,lock_prob _ _ (by simp)]
  simp [O,Finset.card_image_of_injective _ h]

def first (off : Finset I) (i : I) := locks off {i}
theorem first_prob {off : Finset I} {i : I} (s : i ∉ off) (η : ℝ) :
    chance η (first off i) = (1-η)^off.card * η := by
  rw [first,lock_prob _ _ (by simp [s])]
  simp

theorem another {off : Finset I} {i j : I} (s : i ∉ off) (e : i ≠ j)
    (u : 0 ≤ η) (v : η ≤ 1) :
    chance η (fun H => first off i H ∧ H j = true) ≤ (1-η)^off.card * η * η := by
  by_cases w : j ∈ off
  · have t (H : I → Bool) : ¬ (first off i H ∧ H j = true) := by
      rintro ⟨l,b⟩
      exact Bool.false_ne_true ((l.1 j w).symm.trans b)
    simp only [chance,t,ite_false,Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr v) _) u) u
  have a : (fun H => first off i H ∧ H j = true) = locks off {i,j} := by
    funext H
    simp [first,locks,and_assoc]
  rw [a,lock_prob _ _ (by simp [s,w])]
  simp [e,pow_two,mul_assoc]

end CohenWords
