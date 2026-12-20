module

public import SKR102MarkedGaussianFixedBatch

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {d m : ℕ}
variable {ω : ProbabilityMeasure GramPoint} {Y : GramPoint→ℝ}

def r102MarkedGaussianBase (ω : ProbabilityMeasure GramPoint) (Γ β : ℝ) (K : Kern) (d : ℕ) :
    Measure (GRow d) :=
  (iidPaths ω.toMeasure d).prod (iidPaths (ringLaw Γ β K) d)

def r102MarkedGaussianSample (ω : ProbabilityMeasure GramPoint) (Γ β : ℝ) (K : Kern) (d : ℕ) :
    Measure (GDraw d) :=
  (r102MarkedGaussianBase ω Γ β K d).prod (gaussianReal 0 1)

def r102MarkedOneW (Γ : ℝ) (hb : 0<β) (K : Kern) (Y : GramPoint→ℝ) (b : GramPoint) :=
  r102MarkedCavityWeight Γ hb K b.2 (gramRadius b) (Y b)

def r102MarkedRandomConditionalGain (Γ : ℝ) (hb : 0<β) (K : Kern) (ω : ProbabilityMeasure GramPoint)
    (Y : GramPoint→ℝ) (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :=
  (∫ x,(∏ i,r102MarkedOneW Γ hb K Y (x i)) * r102MarkedGaussianThermalGain Γ hb K Y x l F
    ∂iidPaths ω.toMeasure d) / (∫ b,r102MarkedOneW Γ hb K Y b ∂ω.toMeasure)^d

theorem r102_marked_gBase_prob (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (ω : ProbabilityMeasure GramPoint) (d : ℕ) :
    IsProbabilityMeasure (r102MarkedGaussianBase ω Γ β K d) := by
  have := r102_marked_ring_probability hg hb K
  unfold r102MarkedGaussianBase
  infer_instance

theorem r102_marked_gSample_prob (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (ω : ProbabilityMeasure GramPoint) (d : ℕ) :
    IsProbabilityMeasure (r102MarkedGaussianSample ω Γ β K d) := by
  have := r102_marked_gBase_prob hg hb K ω d
  unfold r102MarkedGaussianSample
  infer_instance

theorem r102_marked_g_mass_mean (hg : 0≤Γ) (hb : 0<β) (K : Kern) (Y : GramPoint→ℝ)
    (x : Fin d→GramPoint) :
    (∫ p,gMass hb Y (x,p) ∂iidPaths (ringLaw Γ β K) d) =
      ∏ i,r102MarkedOneW Γ hb K Y (x i) := by
  have := r102_marked_ring_probability hg hb K
  exact integral_fintype_prod_eq_prod
    (fun i p=>Real.exp (siteExponent hb (x i).2 (gramRadius (x i)) (Y (x i)) p))

theorem r102_marked_g_random_mass_integrable (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hY : Measurable Y) (hW : Integrable (r102MarkedOneW Γ hb K Y) ω.toMeasure) (d : ℕ) :
    Integrable (gMass (d:=d) hb Y) (r102MarkedGaussianBase ω Γ β K d) := by
  have := r102_marked_ring_probability hg hb K
  have I : Integrable (fun x : Fin d→GramPoint=>∏ i,r102MarkedOneW Γ hb K Y (x i))
      (iidPaths ω.toMeasure d) := Integrable.fintype_prod (f:=fun _=>r102MarkedOneW Γ hb K Y) (fun _=>hW)
  refine g_pos_fubini (g_mass_meas hb d hY) (fun _=>Finset.prod_pos fun _ _=>Real.exp_pos _) I ?_
  refine .of_forall fun x=>⟨Finset.prod_pos (fun i _=>r102_marked_cavity_weight_positive hg hb K _ _ _),?_⟩
  exact r102_marked_g_mass_mean hg hb K Y x

theorem r102_marked_g_random_integrable (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hY : Measurable Y) (hW : Integrable (r102MarkedOneW Γ hb K Y) ω.toMeasure)
    (hA : ∀ᵐ b ∂ω.toMeasure,admissiblePoint hb b) (d : ℕ) :
    Integrable (gWeight (d:=d) hb Y) (r102MarkedGaussianSample ω Γ β K d) := by
  have := r102_marked_ring_probability hg hb K
  have := r102_marked_gBase_prob hg hb K ω d
  refine g_pos_fubini (g_weight_meas hb d hY) (fun _=>Real.exp_pos _)
    (r102_marked_g_random_mass_integrable hg hb K hY hW d) ?_
  have a : ∀ᵐ x ∂r102MarkedGaussianBase ω Γ β K d, ∀ i,admissiblePoint hb (x.1 i) :=
    Measure.quasiMeasurePreserving_fst.ae (g_pi_all hA d)
  filter_upwards [a] with x hx
  exact ⟨Finset.prod_pos (fun _ _=>Real.exp_pos _),g_mass_identity hb Y x hx⟩

theorem r102_marked_g_random_normalizer (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hY : Measurable Y) (hW : Integrable (r102MarkedOneW Γ hb K Y) ω.toMeasure)
    (hA : ∀ᵐ b ∂ω.toMeasure,admissiblePoint hb b) (d : ℕ) :
    (∫ z,gWeight hb Y z ∂r102MarkedGaussianSample ω Γ β K d) =
      (∫ b,r102MarkedOneW Γ hb K Y b ∂ω.toMeasure)^d := by
  have := r102_marked_ring_probability hg hb K
  have := r102_marked_gBase_prob hg hb K ω d
  have i := r102_marked_g_random_integrable hg hb K hY hW hA d
  rw [r102MarkedGaussianSample,integral_prod _ i]
  have a : ∀ᵐ x ∂r102MarkedGaussianBase ω Γ β K d, ∀ i,admissiblePoint hb (x.1 i) :=
    Measure.quasiMeasurePreserving_fst.ae (g_pi_all hA d)
  refine Eq.trans (b:=∫ x,gMass hb Y x ∂r102MarkedGaussianBase ω Γ β K d)
    (integral_congr_ae (a.mono fun x h=>g_mass_identity hb Y x h)) ?_
  rw [r102MarkedGaussianBase,integral_prod _ (r102_marked_g_random_mass_integrable hg hb K hY hW d)]
  simp_rw [r102_marked_g_mass_mean hg hb K Y]
  change (∫ x,∏ i,r102MarkedOneW Γ hb K Y (x i) ∂Measure.pi (fun _ : Fin d=>ω.toMeasure))=_
  rw [integral_fintype_prod_eq_pow (r102MarkedOneW Γ hb K Y),Fintype.card_fin]

theorem r102_marked_g_random_numerator (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hY : Measurable Y) (hW : Integrable (r102MarkedOneW Γ hb K Y) ω.toMeasure)
    (hA : ∀ᵐ b ∂ω.toMeasure,admissiblePoint hb b) (l : Fin m→Fin d)
    {F : PinPanel d→ᵇ ℝ} (b : ∀ B,|F B|≤1) :
    (∫ z,gWeight hb Y z * gMark hb l F z.1 ∂r102MarkedGaussianSample ω Γ β K d) =
      ∫ x,(∏ i,r102MarkedOneW Γ hb K Y (x i)) * r102MarkedGaussianThermalGain Γ hb K Y x l F
        ∂iidPaths ω.toMeasure d := by
  have := r102_marked_ring_probability hg hb K
  have := r102_marked_gBase_prob hg hb K ω d
  have := r102_marked_gSample_prob hg hb K ω d
  have i := g_mark_int (r102_marked_g_random_integrable hg hb K hY hW hA d)
    ((g_mark_meas hb l F).comp measurable_fst) (fun z=>g_mark_cap hb l b z.1)
  have j := g_mark_int (r102_marked_g_random_mass_integrable hg hb K hY hW d)
    (g_mark_meas hb l F) (g_mark_cap hb l b)
  simp only [Function.comp_def] at i
  rw [r102MarkedGaussianSample,integral_prod _ i]
  have a : ∀ᵐ x ∂r102MarkedGaussianBase ω Γ β K d, ∀ i,admissiblePoint hb (x.1 i) :=
    Measure.quasiMeasurePreserving_fst.ae (g_pi_all hA d)
  refine Eq.trans (b:=∫ x,gMass hb Y x*gMark hb l F x ∂r102MarkedGaussianBase ω Γ β K d) ?_ ?_
  · apply integral_congr_ae
    filter_upwards [a] with x hx
    rw [integral_mul_const,g_mass_identity hb Y x hx]
  rw [r102MarkedGaussianBase,integral_prod _ j]
  apply integral_congr_ae
  filter_upwards [g_pi_all hA d] with x hx
  simpa only [g_mass_identity hb Y (x,_) hx,r102MarkedOneW] using
    r102_marked_gaussian_row_moment hg hb K Y x hx l F

set_option maxHeartbeats 800000 in
/-- Fixed directing distribution ω and fixed conditional Gaussian field Y:
genuine random-panel marked iid ratio, with the exact common normalization.
No distribution or selection of ω from the original model is presumed. -/
theorem r102_marked_g_random_trial_limit (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (hY : Measurable Y) (hW : Integrable (r102MarkedOneW Γ hb K Y) ω.toMeasure)
    (hA : ∀ᵐ b ∂ω.toMeasure,admissiblePoint hb b)
    (l : Fin m→Fin d) {F : PinPanel d→ᵇ ℝ} (b : ∀ B,|F B|≤1) :
    Tendsto (fun L=>∫ z,gTrial hb Y l F z ∂iidPaths (r102MarkedGaussianSample ω Γ β K d) L)
      atTop (𝓝 (r102MarkedRandomConditionalGain Γ hb K ω Y l F)) := by
  have := r102_marked_gSample_prob hg hb K ω d
  have j := r102_marked_g_random_integrable hg hb K hY hW hA d
  have i := g_mark_int j ((g_mark_meas hb l F).comp measurable_fst)
    (fun z=>g_mark_cap hb l b z.1)
  have wp (a : GramPoint) : 0<r102MarkedOneW Γ hb K Y a :=
    r102_marked_cavity_weight_positive hg hb K a.2 (gramRadius a) (Y a)
  have hz : 0<∫ b,r102MarkedOneW Γ hb K Y b ∂ω.toMeasure := by
    have nonneg : 0≤ᵐ[ω.toMeasure] r102MarkedOneW Γ hb K Y :=
      ae_of_all _ (fun a=>(wp a).le)
    apply (integral_pos_iff_support_of_nonneg_ae nonneg hW).mpr
    have s : Function.support (r102MarkedOneW Γ hb K Y)=Set.univ :=
      Set.eq_univ_of_forall (fun a=>(wp a).ne')
    rw [s,measure_univ]
    exact zero_lt_one
  have z : 0<∫ p,gWeight hb Y p ∂r102MarkedGaussianSample ω Γ β K d := by
    rw [r102_marked_g_random_normalizer hg hb K hY hW hA]
    exact pow_pos hz _
  have hφ (p : GDraw d) : |gWeight hb Y p*gMark hb l F p.1|≤gWeight hb Y p := by
    have hp : 0<gWeight hb Y p := Real.exp_pos _
    rw [abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (g_mark_cap hb l b p.1)
  have lim := g_draw_limit ((g_weight_meas hb d hY).mul ((g_mark_meas hb l F).comp measurable_fst))
    (g_weight_meas hb d hY) i j hφ (fun _=>Real.exp_pos _) z
  simp only [Pi.mul_apply,Function.comp_apply] at lim
  rw [r102_marked_g_random_numerator hg hb K hY hW hA l b,
    r102_marked_g_random_normalizer hg hb K hY hW hA] at lim
  exact lim

#print axioms SK.r102_marked_g_random_integrable
#print axioms SK.r102_marked_g_random_normalizer
#print axioms SK.r102_marked_g_random_numerator
#print axioms SK.r102_marked_g_random_trial_limit
end SK
