import CohenWords.Thick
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

variable {I : Type} [Fintype I] {ρ : I → ℝ} {bnd : ℝ}
def risk (ρ : I → ℝ) (p : I → Prop) := ∑ i, if p i then ρ i else 0

theorem risk_mono {p q : I → Prop} (t : ∀ i, 0 ≤ ρ i) (u : ∀ i, p i → q i) :
    risk ρ p ≤ risk ρ q := by
  apply Finset.sum_le_sum
  intro i _
  by_cases a : p i
  · simp [a,u _ a]
  by_cases b : q i <;> simp [a,b,t]

theorem risk_measurable (ρ : I → ℝ) {p : I → Tape → Prop}
    (t : ∀ i, MeasurableSet {x | p i x}) :
    Measurable (fun x => risk ρ (fun i => p i x)) :=
  Finset.measurable_fun_sum _ fun i _ => Measurable.ite (t i) measurable_const measurable_const

theorem risk_sum {U : Set Tape} (h : MeasurableSet U) (ρ : I → ℝ)
    {p : I → Tape → Prop} (t : ∀ i, MeasurableSet {x | p i x})
    (a : ∀ x ∈ U, risk ρ (fun i => p i x) ≤ bnd) :
    ∑ i, fairHaar.real (U ∩ {x | p i x}) * ρ i ≤ fairHaar.real U * bnd := by
  let F (i : I) := (U ∩ {x | p i x}).indicator (fun _ => ρ i)
  have d (i) (_ : i ∈ Finset.univ) : Integrable (F i) fairHaar :=
    (integrable_const _).indicator (h.inter (t i))
  have v : (fun x => ∑ i, F i x) ≤ U.indicator (fun _ => bnd) := by
    intro x
    by_cases b : x ∈ U
    · rw [Set.indicator_of_mem b]
      apply le_trans _ (a x b)
      apply Finset.sum_le_sum
      intro i _
      by_cases z : p i x <;> simp [F,b,z]
    simp [F,Set.indicator,b]
  have e := integral_mono (integrable_finsetSum _ d) ((integrable_const _).indicator h) v
  rw [integral_finsetSum _ d,integral_indicator_const bnd h,smul_eq_mul] at e
  have u (i) : (∫ x, F i x ∂fairHaar) = fairHaar.real (U ∩ {x | p i x}) * ρ i := by
    rw [show F i = _ from rfl]
    exact integral_indicator_const _ (h.inter (t i))
  simpa only [u] using e

theorem step_sum {U : Set Tape} (h : MeasurableSet U) (s : U ⊆ win w)
    (m : 5 * fairHaar.real (win w) < 6 * fairHaar.real U)
    {p : I → Tape → Prop} (o : ∀ i, IsOpen {y | p i y}) (t : ∀ i, 0 ≤ ρ i)
    (c : 0 ≤ bnd) (a : ∀ x ∈ U, risk ρ (fun i => ¬ p i x) ≤ bnd) :
    risk ρ (fun i => ¬ Accepted L w (p i)) ≤ 3 * bnd := by
  have e := risk_sum h ρ (p:=fun i y => ¬ p i y)
    (fun i => (o i).measurableSet.compl) a
  apply le_of_mul_le_mul_left _ (win_pos w)
  have y : fairHaar.real U ≤ fairHaar.real (win w) := measureReal_mono s
  refine le_trans ?_ (show 3 * (fairHaar.real U * bnd) ≤ _ from by
    rw [← mul_assoc,mul_comm (3:ℝ),mul_assoc];exact mul_le_mul_of_nonneg_right y (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 3))
  unfold risk
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  split
  · rename_i b
    exact mul_le_mul_of_nonneg_right (loss_gap m s b) (t i)
  rw [mul_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) (t i)

variable {J : ℕ → Type} [∀ k, Fintype (J k)] {q : Tape → Prop}
theorem average_measure (h : High L w q)
    (p : ∀ k, J k → Tape → Prop) (o : ∀ k i, IsOpen {y | p k i y})
    (rates : ∀ k, J k → ℝ) (t : ∀ k i, 0 ≤ rates k i)
    (c : 0 ≤ bnd)
    (a : ∀ x, Fits x w → q x → ∀ᶠ k in atTop, risk (rates k) (fun i => ¬ p k i x) ≤ bnd) :
    ∀ᶠ k in atTop, risk (rates k) (fun i => ¬ Accepted L w (p k i)) ≤ 3 * bnd := by
  obtain ⟨U,v,s,m,g⟩ := usable h (fun k x => risk (rates k) (fun i => ¬ p k i x) ≤ bnd)
    (fun k => measurableSet_le (risk_measurable (p:=fun i y => ¬ p k i y) _
      (fun i => (o k i).measurableSet.compl)) measurable_const) a
  exact g.mono fun k u => step_sum v s m (o k) (t k) c u

end CohenWords
