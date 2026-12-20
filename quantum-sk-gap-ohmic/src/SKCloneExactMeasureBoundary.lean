module
public import SKCloneTwoFlipSupport
public import SKCloneBridgeTails
public import Mathlib.Probability.Moments.MGFAnalytic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace SK

/-- The literal law of the original one-spin temporal mean, with
    arbitrary finite real dyad potential retained before normalization. -/
def cloneMeanTilt (Γ β : ℝ) (F : History 1→ℝ) : Measure ℝ :=
  Measure.map (timeMean β (0:Fin 1)) ((freeLoops 1 Γ β).withDensity
    (fun p=>ENNReal.ofReal (Real.exp (F p))))

theorem clone_tilted_mean_interior_support {Γ β m ε : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    {F : History 1→ℝ} (hF : Measurable F) (hm : m∈Ioo (-1:ℝ) 1) (hε : 0<ε) :
    0<cloneMeanTilt Γ β F (Ioo (m-ε) (m+ε)) := by
  unfold cloneMeanTilt
  rw [Measure.map_apply (mean_tame β (0:Fin 1)).1 measurableSet_Ioo]
  apply pos_iff_ne_zero.mpr
  intro hz
  exact (clone_free_mean_interior_support hΓ hβ hm hε).ne'
    (withDensity_absolutelyContinuous' (hF.exp.ennreal_ofReal.aemeasurable)
      (Eventually.of_forall fun p=>(ENNReal.ofReal_pos.mpr (Real.exp_pos (F p))).ne') hz)

/-- A continuous bilateral Laplace identity under the exact mean
    law holds at every interior mean, not just almost everywhere. -/
theorem clone_ae_eq_on_actual_mean_interval {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    {F : History 1→ℝ} (hF : Measurable F) {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : f =ᵐ[cloneMeanTilt Γ β F] g) : ∀ m∈Ioo (-1:ℝ) 1,f m=g m := by
  classical
  intro m hm
  by_contra hn
  have hop : IsOpen {z : ℝ|f z≠g z} := (isClosed_eq hf hg).isOpen_compl
  have hnb := hop.mem_nhds (show m∈{z : ℝ|f z≠g z} from hn)
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hnb
  rw [Real.ball_eq_Ioo] at hs
  exact (clone_tilted_mean_interior_support hΓ hβ hF hm hε).ne'
    (measure_mono_null hs (ae_iff.mp he))

theorem clone_bounded_density_continuous_laplace {u M : ℝ} {v : ℝ≥0} {f : ℝ→ℝ}
    (hM : ∀ z,f z≤M) :
    Continuous (fun m=>∫ z,Real.exp (m*z) ∂(gaussianReal u v).withDensity
      (fun z=>ENNReal.ofReal (f z))) := by
  let μ := (gaussianReal u v).withDensity (fun z=>ENNReal.ofReal (f z))
  let α := ENNReal.ofReal M • gaussianReal u v
  have hle : μ≤α := by
    unfold μ α
    rw [← withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun z=>ENNReal.ofReal_le_ofReal (hM z))
  let _ : IsFiniteMeasure μ := ⟨lt_of_le_of_lt (hle univ) (by simp [α,Measure.smul_apply])⟩
  have hμ (t : ℝ) : Integrable (fun z=>Real.exp (t*z)) μ :=
    ((integrable_exp_mul_gaussianReal (μ:=u) (v:=v) t).smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  exact continuous_mgf (X:=id) (μ:=μ) hμ

/-- Exact final analytic contradiction from the two genuine
    identities in R102: mean-density cancellation and the bridge law.
    This does not claim those model-specific identities have been
    constructed. -/
theorem clone_original_ae_laplace_no_escape {Γ β u y c M : ℝ} {v : ℝ≥0}
    (hΓ : 0<Γ) (hβ : 0<β) (hv : v≠0) (hc : 0<c)
    {F : History 1→ℝ} (hF : Measurable F) {f : ℝ→ℝ}
    (hM : ∀ z,f z≤M) (htop : Tendsto f atTop (𝓝 0)) (hbot : Tendsto f atBot (𝓝 0))
    (hEq : (fun m=>∫ z,Real.exp (m*z) ∂(gaussianReal u v).withDensity
      (fun z=>ENNReal.ofReal (f z))) =ᵐ[cloneMeanTilt Γ β F]
        (fun m=>c*Real.exp (y*m+(v:ℝ)*m^2/2))) : False :=
  clone_laplace_no_escape hv hc hM htop hbot
    (clone_ae_eq_on_actual_mean_interval hΓ hβ hF (clone_bounded_density_continuous_laplace hM) (by fun_prop) hEq)

end SK
end
end
#print axioms SK.clone_tilted_mean_interior_support
#print axioms SK.clone_ae_eq_on_actual_mean_interval
#print axioms SK.clone_original_ae_laplace_no_escape
