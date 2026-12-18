module

public import Paper3.GibbsMean
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Paper3.Interp
variable {Ω ι : Type} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]
structure Regular (Y D : ℝ → Ω → ℝ) : Prop where
  valB : ∀ u, B (Y u)
  derivB : ∀ u, B (D u)
  derivative : ∀ u w, HasDerivAt (fun z => Y z w) (D u w) u
  loc : ∀ u, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ v in 𝓝 u, ∀ w, |Y v w| ≤ C ∧ |D v w| ≤ C

variable {Y D : ℝ → Ω → ℝ}
theorem derivative_I (h : Regular Y D) {f : Ω → ℝ} (hf : B f) (u : ℝ) :
    HasDerivAt (fun z => I μ (Y z) f) (I μ (Y u) (fun w => D u w * f w)) u := by
  obtain ⟨C,hC,hl⟩ := h.loc u
  obtain ⟨b,hb,hh⟩ := hf.bd
  let F := fun z w => Real.exp (Y z w) * f w
  let G := fun z w => Real.exp (Y z w) * (D z w * f w)
  let S := {v | ∀ w, |Y v w| ≤ C ∧ |D v w| ≤ C}
  have hs : S ∈ 𝓝 u := hl
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=G)
    (bound:=fun _ => Real.exp C * (C*b)) hs
    (Eventually.of_forall fun z => ((h.valB z).es.mul hf).meas.aestronglyMeasurable)
    (((h.valB u).es.mul hf).int μ)
    (((h.valB u).es.mul ((h.derivB u).mul hf)).meas.aestronglyMeasurable)
    (ae_of_all _ fun w z hz => ?_) (integrable_const _) (ae_of_all _ fun w z _ => ?_)).2
  · simp only [G,Real.norm_eq_abs,abs_mul,Real.abs_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hz w).1))
      (mul_le_mul (hz w).2 (hh w) (abs_nonneg _) hC) (by positivity) (Real.exp_pos _).le
  · simp only [G,← mul_assoc]
    exact (h.derivative z w).exp.mul_const (f w)

theorem derivative_Z (h : Regular Y D) (u : ℝ) :
    HasDerivAt (fun z => Z μ (Y z)) (I μ (Y u) (D u)) u := by
  simpa only [I,Z,mul_one] using derivative_I μ h (B.const 1) u

theorem derivative_log (hm : 0 < μ.real Set.univ) (h : Regular Y D) (u : ℝ) :
    HasDerivAt (fun z => Real.log (Z μ (Y z))) (E μ (Y u) (D u)) u :=
  (derivative_Z μ h u).log (positive μ hm (h.valB u)).ne'

theorem derivative_E (hm : 0 < μ.real Set.univ) (h : Regular Y D) {f : Ω → ℝ}
    (hf : B f) (u : ℝ) :
    HasDerivAt (fun z => E μ (Y z) f)
      (E μ (Y u) (fun w => D u w * f w) - E μ (Y u) f * E μ (Y u) (D u)) u := by
  have hn := (positive μ hm (h.valB u)).ne'
  unfold E
  convert (derivative_I μ h hf u).div (derivative_Z μ h u) hn using 1 <;>
    first | rfl | field_simp

theorem linear_regular {y f : Ω → ℝ} (hy : B y) (hf : B f) :
    Regular (fun v w => y w - (-v) * f w) (fun _ => f) := by
  refine ⟨fun v => hy.sub (hf.cm _),fun _ => hf,?_,?_⟩
  · intro u w
    simpa using (((hasDerivAt_id' u).neg.mul_const (f w)).const_sub (y w))
  · intro u
    obtain ⟨a,ha,h⟩ := hy.bd
    obtain ⟨b,hb,k⟩ := hf.bd
    refine ⟨a + (|u|+1)*b + b,by positivity,?_⟩
    filter_upwards [(continuous_abs.tendsto u).eventually (gt_mem_nhds (show |u| < |u|+1 by linarith))] with v hv
    intro w
    have hv' : |v| ≤ |u|+1 := le_of_lt hv
    have hs : |(-v)*f w| ≤ (|u|+1)*b := by
      rw [abs_mul,abs_neg]; exact mul_le_mul hv' (k w) (abs_nonneg _) (by positivity)
    exact ⟨(abs_sub _ _).trans ((add_le_add (h w) hs).trans (le_add_of_nonneg_right hb)),
      (k w).trans (le_add_of_nonneg_left (by positivity))⟩
end Paper3.Interp
