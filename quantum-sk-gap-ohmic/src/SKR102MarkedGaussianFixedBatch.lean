module

public import SKR102MarkedGaussianRowMoments

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {d m : ℕ}

/-- A row of d independent paths, each from the same original
marked ring, and a standard real Gaussian for the exact row Gram. -/
def r102MarkedGaussianFixedSample (Γ β : ℝ) (K : Kern) (d : ℕ) :=
  (iidPaths (ringLaw Γ β K) d).prod (gaussianReal 0 1)

def r102MarkedGaussianFixedTrial (hb : 0<β) (Y : GramPoint→ℝ) (x : Fin d→GramPoint)
    (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) {L : ℕ} (z : Fin L→(Fin d→History 1)×ℝ) : ℝ :=
  gTrial hb Y l F (fun i=>( (x,(z i).1),(z i).2))

/-- The actual marked normalizing Gaussian score is integrable over
the marked finite-panel law, with no unmarked-law substitution. -/
theorem r102_marked_gaussian_fixed_weight_integrable (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {Y : GramPoint→ℝ} (hY : Measurable Y) (x : Fin d→GramPoint)
    (hx : ∀ i,admissiblePoint hb (x i)) :
    Integrable (fun z : (Fin d→History 1)×ℝ=>gWeight hb Y ((x,z.1),z.2))
      (r102MarkedGaussianFixedSample Γ β K d) := by
  have : IsProbabilityMeasure (ringLaw Γ β K) := r102_marked_ring_probability hg hb K
  have mf : Measurable (fun p : Fin d→History 1 => gMass hb Y (x,p)) :=
    (g_mass_meas hb d hY).comp (measurable_const.prodMk measurable_id)
  have mfj : Measurable (fun z : (Fin d→History 1)×ℝ=>gWeight hb Y ((x,z.1),z.2)) :=
    (g_weight_meas hb d hY).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hcap (i : Fin d) : ∃ C : ℝ, ∀ p : History 1,
      |Real.exp (siteExponent hb (x i).2 (gramRadius (x i)) (Y (x i)) p)| ≤ C :=
    (tame_exp (spin_bounded β ((β^2/2)•(x i).2) (gramRadius (x i)) (Y (x i)))).2
  choose C hC using hcap
  have mi : Integrable (fun p : Fin d→History 1 => gMass hb Y (x,p))
      (iidPaths (ringLaw Γ β K) d) := by
    refine (integrable_const (∏ i,C i)).mono' mf.aestronglyMeasurable (.of_forall fun p=>?_ )
    rw [Real.norm_eq_abs,gMass,Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun i _=>hC i (p i))
  apply g_pos_fubini mfj (fun _=>Real.exp_pos _) mi
  exact .of_forall fun p=>⟨Finset.prod_pos (fun _ _=>Real.exp_pos _),g_mass_identity hb Y (x,p) hx⟩

/-- Genuine expected normalized Gaussian drawing limit at a fixed panel
under its literal external K. All words use the same drawing family and
one common denominator, including repeated and empty words. This is a
fixed-panel statement, not the thermodynamic selection of a directing law. -/
theorem r102_marked_gaussian_fixed_trial_limit (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {Y : GramPoint→ℝ} (hY : Measurable Y) (x : Fin d→GramPoint)
    (hx : ∀ i,admissiblePoint hb (x i)) (l : Fin m→Fin d)
    {F : PinPanel d→ᵇ ℝ} (hF : ∀ B, |F B|≤1) :
    Tendsto (fun L=>∫ z,r102MarkedGaussianFixedTrial hb Y x l F z
      ∂iidPaths (r102MarkedGaussianFixedSample Γ β K d) L)
      atTop (𝓝 (r102MarkedGaussianThermalGain Γ hb K Y x l F)) := by
  have : IsProbabilityMeasure (ringLaw Γ β K) := r102_marked_ring_probability hg hb K
  let ν := r102MarkedGaussianFixedSample Γ β K d
  have : IsProbabilityMeasure ν := by
    unfold ν r102MarkedGaussianFixedSample
    infer_instance
  let g := fun z : (Fin d→History 1)×ℝ=>gWeight hb Y ((x,z.1),z.2)
  let T := fun z : (Fin d→History 1)×ℝ=>gMark hb l F (x,z.1)
  let f := fun z=>g z*T z
  have mg : Measurable g :=
    (g_weight_meas hb d hY).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have mT : Measurable T :=
    (g_mark_meas hb l F).comp (measurable_const.prodMk measurable_fst)
  have hT (z) : |T z|≤1 := g_mark_cap hb l hF (x,z.1)
  have hp (z) : 0<g z := Real.exp_pos _
  have hi : Integrable g ν := r102_marked_gaussian_fixed_weight_integrable hg hb K hY x hx
  have hj : Integrable f ν := g_mark_int hi mT hT
  have EqG : (∫ z,g z ∂ν) =
      ∫ p,(∫ z,gWeight hb Y ((x,p),z) ∂gaussianReal 0 1) ∂iidPaths (ringLaw Γ β K) d :=
    integral_prod _ hi
  have EqF : (∫ z,f z ∂ν) =
      ∫ p,(∫ z,gWeight hb Y ((x,p),z) ∂gaussianReal 0 1)*gMark hb l F (x,p)
        ∂iidPaths (ringLaw Γ β K) d := by
    rw [show ν=(iidPaths (ringLaw Γ β K) d).prod (gaussianReal 0 1) from rfl,integral_prod _ hj]
    simp only [f,g,T,integral_mul_const]
  have hpos : 0<∫ z,g z ∂ν := by
    rw [EqG,r102_marked_gaussian_row_mass hg hb K Y x hx]
    exact Finset.prod_pos (fun i _=>r102_marked_cavity_weight_positive hg hb K _ _ _)
  have c : ∀ z, |f z|≤g z := fun z=>by
    change |g z*T z|≤g z
    rw [abs_mul,abs_of_pos (hp z)]
    exact mul_le_of_le_one_right (hp z).le (hT z)
  have hlim := g_draw_limit (mg.mul mT) mg hj hi c hp hpos
  change Tendsto (fun L=>∫ z,drawRatio f g z ∂iidPaths ν L) atTop
    (𝓝 ((∫ z,f z ∂ν)/(∫ z,g z ∂ν))) at hlim
  rw [EqF,EqG,r102_marked_gaussian_word_normalized hg hb K Y x hx] at hlim
  exact hlim

#print axioms SK.r102_marked_gaussian_fixed_weight_integrable
#print axioms SK.r102_marked_gaussian_fixed_trial_limit
end SK
