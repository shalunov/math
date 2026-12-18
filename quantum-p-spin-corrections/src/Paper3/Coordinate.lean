module

public import Paper3.Field
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Paper3.Interp
variable {Ω ι : Type} [MeasurableSpace Ω]
variable [Fintype ι] {A : ι → Ω → ℝ}
variable (μ : Measure Ω) [IsFiniteMeasure μ]

theorem Z_meas (hA : ∀ i, B (A i)) (c : ι → ℝ) :
    Measurable (fun g => Z μ (Y A c g)) :=
  (form_meas hA c (fun i => c i*c i/2)).exp.stronglyMeasurable.integral_prod_right'.measurable

theorem E_meas (hA : ∀ i, B (A i)) (c : ι → ℝ) {f : Ω → ℝ} (hf : B f) :
    Measurable (fun g => E μ (Y A c g) f) := by
  have hm : Measurable (fun z : (ι → ℝ) × Ω => Real.exp (Y A c z.1 z.2)*f z.2) :=
    (form_meas hA c (fun i => c i*c i/2)).exp.mul (hf.meas.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.div (Z_meas μ hA c)

theorem E_finite (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) (c : ι → ℝ)
    {f : Ω → ℝ} (hf : B f) : B (fun g => E μ (Y A c g) f) := by
  obtain ⟨k,_,hk⟩ := hf.bd
  exact B.of_bound (E_meas μ hA c hf) (fun g => E_bd μ hm (Y_B hA _ g) hf hk)

theorem logZ_int (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) {c : ι → ℝ}
    (hc : ∀ i, |c i| ≤ 1) :
    Integrable (fun g => Real.log (Z μ (Y A c g))) (Conc.product ι) := by
  choose k _ hk using fun i => (hA i).bd
  apply ((integrable_const |Real.log (μ.real Set.univ)|).add (guard_int k)).mono'
    (Z_meas μ hA c).log.aestronglyMeasurable
  exact ae_of_all _ fun g => by
    rw [Real.norm_eq_abs]
    exact logZ_bd μ hm (Y_B hA _ g) (Y_bd hk hc g)

def varTerm (A : ι → Ω → ℝ) (c : ι → ℝ) (i : ι) (g : ι → ℝ) :=
  c i * E μ (Y A c g) (fun w => A i w*A i w) -
  c i * (E μ (Y A c g) (A i)*E μ (Y A c g) (A i))

theorem var_B (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i)) (c : ι → ℝ) (i : ι) :
    B (varTerm μ A c i) := by
  have a := E_finite μ hm hA c (hA i)
  have b := E_finite μ hm hA c ((hA i).mul (hA i))
  exact (b.cm (c i)).sub ((a.mul a).cm (c i))

theorem coordinate_deriv [DecidableEq ι] (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i))
    (c g : ι → ℝ) (i : ι) (x : ℝ) :
    HasDerivAt (fun v => E μ (Y A c (Function.update g i v)) (A i))
      (varTerm μ A c i (Function.update g i x)) x := by
  have h : Regular (fun v => Y A c (Function.update g i v)) (fun _ w => c i*A i w) := by
    have e : (fun v => Y A c (Function.update g i v)) =
        fun v w => Y A c (Function.update g i 0) w - (-v)*(c i*A i w) :=
      funext fun v => funext fun w => Y_update A c g i v w
    rw [e]; exact linear_regular (Y_B hA _ _) ((hA i).cm _)
  have h' := derivative_E μ hm h (hA i) x
  simp only [mul_assoc,E_cm] at h'
  unfold varTerm
  convert h' using 1
  ring

theorem coordinate_ibp (hm : 0 < μ.real Set.univ) (hA : ∀ i, B (A i))
    (c : ι → ℝ) (i : ι) :
    (∫ g, g i * E μ (Y A c g) (A i) ∂Conc.product ι) =
    ∫ g, varTerm μ A c i g ∂Conc.product ι := by
  classical
  have a := E_finite μ hm hA c (hA i)
  have b := var_B μ hm hA c i
  obtain ⟨k,_,hk⟩ := a.bd
  obtain ⟨l,_,hl⟩ := b.bd
  exact Conc.stein_product i a.meas b.meas hk hl (fun g x => coordinate_deriv μ hm hA c g i x)
end Paper3.Interp
