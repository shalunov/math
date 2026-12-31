import CohenWords.CatSearch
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
namespace HiddenLC
open CohenWords
open FirstJump.Prescribed (OneGeneric)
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

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty J]
def uniform (_ : I → J) : ℝ := ∏ _ : I, 1 / (Fintype.card J : ℝ)

theorem uniform_pos (h : I → J) : 0 ≤ uniform h := by unfold uniform; positivity

theorem uniform_total (I J : Type) [DecidableEq I] [Fintype I] [Fintype J] [Nonempty J] :
    (∑ h : I → J, uniform h) = 1 := by
  have t : (0:ℝ) < Fintype.card J := by positivity
  unfold uniform
  rw [← Fintype.prod_sum (fun (_ : I) (_ : J) => 1 / (Fintype.card J : ℝ))]
  simp [t.ne']

theorem miss_one [DecidableEq I] (s : Finset I) (a : J) :
    risk uniform (fun H : I → J => ∀ i ∈ s, H i ≠ a) =
      (1-1/(Fintype.card J : ℝ))^s.card := by
  let r := 1/(Fintype.card J : ℝ)
  let T (i : I) (b : J) := if i ∈ s ∧ b = a then (0:ℝ) else r
  have h (H : I → J) :
      (@ite ℝ (∀ i ∈ s, H i ≠ a) (Classical.propDecidable _) (uniform H) 0) = ∏ i, T i (H i) := by
    split
    · rename_i x
      exact Finset.prod_congr rfl fun i _ => (ite_eq_right (fun v => x i v.1 v.2)).symm
    rename_i x
    push Not at x
    obtain ⟨i,u,v⟩ := x
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [T,u,v])).symm
  have t : (0:ℝ) < Fintype.card J := by positivity
  have g : (∑ _ : J, r) = 1 := by simp [r,t.ne']
  have y (i : I) : (∑ j, T i j) = if i ∈ s then 1-r else 1 := by
    by_cases m : i ∈ s
    · have w (j : J) : T i j = r - (if j = a then r else 0) := by
        by_cases e : j = a <;> simp [T,m,e]
      simp_rw [w]
      rw [Finset.sum_sub_distrib,g]
      simp [m]
    simpa [T,m] using g
  unfold risk
  simp_rw [h]
  rw [← Fintype.prod_sum T]
  simp_rw [y]
  rw [← Finset.prod_filter]
  simp [r]

theorem miss_some [DecidableEq I] (s : Finset I) :
    risk uniform (fun H : I → J => ∃ a, ∀ i ∈ s, H i ≠ a) ≤
      Fintype.card J * (1-1/(Fintype.card J : ℝ))^s.card := by
  let v (a : J) (H : I → J) := @ite ℝ (∀ i ∈ s, H i ≠ a) (Classical.propDecidable _) (uniform H) 0
  have y (H : I → J) (a : J) : 0 ≤ v a H := by unfold v; split;exact uniform_pos _;exact le_rfl
  calc
    _ ≤ ∑ H, ∑ a, v a H := by
      apply Finset.sum_le_sum
      intro H _
      split
      · rename_i u
        obtain ⟨a,m⟩ := u
        exact (show uniform H = v a H from (ite_eq_left m).symm).le.trans
          (Finset.single_le_sum (f:=fun a => v a H) (fun i _ => y H i) (Finset.mem_univ _))
      exact Finset.sum_nonneg fun i _ => y H i
    _ = _ := by
      rw [Finset.sum_comm]
      have e (a : J) : (∑ H, v a H) = (1-1/(Fintype.card J : ℝ))^s.card := miss_one s a
      simp_rw [e]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem many_trials (J : Type) [Fintype J] [Nonempty J] :
    ∃ N : ℕ, Fintype.card J * (1-1/(Fintype.card J : ℝ))^N < 1/4 := by
  have y : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α:=J)
  have a : (0:ℝ) ≤ 1-1/(Fintype.card J : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr y)
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one a
    (sub_lt_self _ (by positivity : (0:ℝ) < 1 / (Fintype.card J : ℝ)))).const_mul (Fintype.card J : ℝ)
  rw [mul_zero] at t
  exact (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).exists

end HiddenLC
