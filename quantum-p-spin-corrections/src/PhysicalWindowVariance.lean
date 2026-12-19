module

public import PhysicalWindowMask
public import PhysicalClockMoments
@[expose] public section

noncomputable section
set_option maxHeartbeats 220000

open MeasureTheory Filter
open scoped ENNReal
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels Paper3.Cut
variable {n : ℕ}
def clockFeature (p : ℕ) (q : Profile n) (x : Spin n) (w : OpenSlots q → ℝ) :
    ℝ → EuclideanSpace ℝ (Word n p) := fun t => FrozenUpper.physical_feature p (atTime (site q) x w t)

theorem labeled_state_fixed_meas {ι : Type} [Fintype ι] (c : ι → Fin n)
    (x : Spin n) (w : ι → ℝ) : Measurable (fun t : ℝ => atTime c x w t) := by
  apply measurable_pi_iff.mpr
  intro i
  apply (measurable_of_countable (fun k : ℕ => xor (x i) (decide (k % 2 = 1)))).comp
    (f:=fun t : ℝ => ∑ a : ι, if c a = i ∧ w a ≤ t then 1 else 0)
  apply Finset.measurable_sum
  intro a _
  by_cases h : c a = i
  · simp only [h,true_and]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  · simp [h]

theorem clockFeature_meas (p : ℕ) (q : Profile n) (x : Spin n) (w : OpenSlots q → ℝ) :
    Measurable (clockFeature p q x w) := by
  change Measurable ((FrozenUpper.physical_feature p) ∘ (fun t => atTime (site q) x w t))
  exact (measurable_of_countable _).comp (labeled_state_fixed_meas (site q) x w)

theorem clockFeature_unit (hn : 0<n) (p : ℕ) (q : Profile n) (x : Spin n) (w : OpenSlots q → ℝ)
    (t : ℝ) : ‖clockFeature p q x w t‖=1 := FrozenUpper.feature_unit hn p _

theorem window_eq_clockFeature (p : ℕ) (δ : ℝ) (q : Profile n) (x : Spin n)
    (w : OpenSlots q → ℝ) (j : ℕ) :
    clockWindowFeature p δ q x w j =
      δ⁻¹ • ∫ t in Set.Icc ((j:ℝ)*δ) (((j:ℝ)+1)*δ), clockFeature p q x w t := rfl

/-- Actual physical version on the labelled, exact-window path, with no assumption
    of a special state or clock law across distinct blocks. -/
theorem actual_window_control (hn : 0<n) (p : ℕ) (M : ℕ) {δ : ℝ} (hδ : 0<δ)
    (q : Profile n) (x : Spin n) (w : OpenSlots q → ℝ)
    (z : EuclideanSpace ℝ (Word n p)) {e : ℝ}
    (he : (∫ t in Set.Icc (0:ℝ) ((M:ℝ)*δ),
      ‖FrozenUpper.physical_feature p (atTime (site q) x w t)-z‖^2) ≤ ((M:ℝ)*δ)*e)
    (j : ℕ) (hj : j<M) :
    ‖clockWindowFeature p δ q x w j-z‖ ≤ Real.sqrt ((M:ℝ)*e) := by
  rw [window_eq_clockFeature]
  have he' : (∫ t in Set.Icc (0:ℝ) ((M:ℝ)*δ),
      ‖clockFeature p q x w t-z‖^2) ≤ ((M:ℝ)*δ)*e := he
  exact window_generic (clockFeature_meas p q x w) (clockFeature_unit hn p q x w) z M hδ he' j hj

#print axioms clockFeature_meas
#print axioms window_eq_clockFeature
#print axioms actual_window_control
end Paper3.OpenGlue
