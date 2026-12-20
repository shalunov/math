module

public import SKClonePrimalMarkedLastSite
public import SKCloneMarkedPriceAndLikelihoodShift
public import SKDWeight

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK
open ScalarCascade

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {A B : P→ℝ}

/-- An additive physical prior changes an unnormalized mass by one
common reference factor. Both measures in the identity are literal. -/
theorem r102_ring_expoz_additive (hA : Tame A) (B : P→ℝ) :
    expoZ (reweight μ A) B = expoZ μ (fun p=>A p+B p)/expoZ μ A := by
  change (∫ p,Real.exp (B p) ∂reweight μ A)=_
  rw [reweight_int hA]
  simp only [←Real.exp_add,expoZ]

theorem r102_ring_additive_integral (hA : Tame A) (hB : Tame B) (f : P→ℝ) :
    (∫ p,f p ∂reweight (reweight μ A) B) =
      ∫ p,f p ∂reweight μ (fun p=>A p+B p) := by
  have := reweight_prob μ hA
  rw [reweight_int hB,reweight_int (tame_add hA hB)]
  rw [r102_ring_expoz_additive hA B,reweight_int hA]
  have E : (∫ p,Real.exp (A p)*(Real.exp (B p)*f p) ∂μ) =
      ∫ p,Real.exp (A p+B p)*f p ∂μ := by simp_rw [←mul_assoc,←Real.exp_add]
  rw [E]
  field_simp [(expo_pos hA).ne',(expo_pos (tame_add hA hB)).ne']

omit [IsProbabilityMeasure μ] in
private theorem r102_integral_one_indicator {S : Set P} (hS : MeasurableSet S) (ν : Measure P) :
    (∫ p,S.indicator (fun _=>(1:ℝ)) p ∂ν)=ν.real S := by
  rw [integral_indicator_const _ hS,smul_eq_mul,mul_one]

/-- Reweighting is associative for bounded measurable real actions.
In particular the marked one-site reference is not an unmarked
thermodynamic limit tilted after selecting its disorder. -/
theorem r102_ring_additive_measure (hA : Tame A) (hB : Tame B) :
    reweight (reweight μ A) B = reweight μ (fun p=>A p+B p) := by
  have : IsProbabilityMeasure (reweight μ A) := reweight_prob _ hA
  have : IsProbabilityMeasure (reweight (reweight μ A) B) := reweight_prob _ hB
  have : IsProbabilityMeasure (reweight μ (fun p=>A p+B p)) := reweight_prob _ (tame_add hA hB)
  ext S hS
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (reweight (reweight μ A) B).real S = (reweight μ (fun p=>A p+B p)).real S
  rw [←r102_integral_one_indicator hS,←r102_integral_one_indicator hS]
  exact r102_ring_additive_integral hA hB _

variable {Γ β : ℝ} {n : ℕ}

theorem r102_marked_ring_probability (hg : 0≤Γ) (hb : 0<β) (K : Kern) :
    IsProbabilityMeasure (ringLaw Γ β K) := by
  have := free_prob hg hb 1
  exact reweight_prob _ (local_tilt_tame β K 1)

/-- The literal restored site at a fixed sampled old path uses the
same external marked oscillator ring, reweighted only by its fresh
row. No marking is dropped from the deleted law or its disorder. -/
theorem r102_marked_last_site_ring (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (g : Fin n→ℝ) (p : History n) :
    clonePrimalMarkedLastSite Γ β K g p =
      reweight (ringLaw Γ β K) (fun t=>rowAction β g (p,t)) := by
  have := free_prob hg hb 1
  rw [ringLaw,r102_ring_additive_measure (local_tilt_tame β K 1) (tame_row (row_action_tame β g) p)]
  unfold clonePrimalMarkedLastSite clonePrimalMarkedRow
  congr 1
  funext t
  exact add_comm _ _

theorem r102_marked_last_mass_ring (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (g : Fin n→ℝ) (p : History n) :
    clonePrimalMarkedLastMass Γ β K g p =
      expoZ (freeLoops 1 Γ β) (localMark β K) *
        expoZ (ringLaw Γ β K) (fun t=>rowAction β g (p,t)) := by
  have := free_prob hg hb 1
  have E : (fun t : History 1=>clonePrimalMarkedRow β K g (p,t)) =
      fun t=>localMark β K t+rowAction β g (p,t) := by
    funext t
    unfold clonePrimalMarkedRow
    exact add_comm _ _
  change expoZ (freeLoops 1 Γ β) (fun t=>clonePrimalMarkedRow β K g (p,t))=_
  rw [E,ringLaw,r102_ring_expoz_additive (local_tilt_tame β K 1)]
  exact (mul_div_cancel₀ _ (expo_pos (local_tilt_tame β K 1)).ne').symm

theorem r102_marked_site_exponent_add (hb : 0<β) (K D : Kern) (s y : ℝ) (p : History 1) :
    siteExponent hb (clonePrimalMarkedLikelihoodCenter β K D) s y p =
      localMark β K p+siteExponent hb D s y p := by
  rw [siteExponent,clone_primal_marked_likelihood_center_eq hb,clone_primal_marked_touch_eq]
  unfold clonePrimalMarkedTouch siteExponent spinExp localMark
  simp only [inner_add_left,Nat.cast_one,one_mul]
  ring

/-- The limiting thermal moment is precisely the actual normalized
marked ring with its residual Gaussian likelihood. The effective D
is altered only in the existing thermal coordinate convention. -/
theorem r102_marked_thermal_is_ring (hg : 0≤Γ) (hb : 0<β)
    (K D : Kern) (s y : ℝ) :
    thermalTilt Γ hb (clonePrimalMarkedLikelihoodCenter β K D) s y =
      reweight (ringLaw Γ β K) (siteExponent hb D s y) := by
  have := free_prob hg hb 1
  rw [thermal_identification hg hb,conditionalSite,exact_mark,ringLaw]
  have hB : Tame (siteExponent hb D s y) := spin_bounded β ((β^2/2) • D) s y
  rw [r102_ring_additive_measure (local_tilt_tame β K 1) hB]
  congr 1
  funext p
  exact r102_marked_site_exponent_add hb K D s y p

def r102MarkedCavityWeight (Γ : ℝ) (hb : 0<β) (K D : Kern) (s y : ℝ) :=
  expoZ (ringLaw Γ β K) (siteExponent hb D s y)

theorem r102_marked_cavity_weight_ratio (hg : 0≤Γ) (hb : 0<β)
    (K D : Kern) (s y : ℝ) :
    r102MarkedCavityWeight Γ hb K D s y =
      cavityW Γ hb (clonePrimalMarkedLikelihoodCenter β K D) s y /
        expoZ (freeLoops 1 Γ β) (localMark β K) := by
  have := free_prob hg hb 1
  unfold r102MarkedCavityWeight cavityW
  rw [ringLaw,r102_ring_expoz_additive (local_tilt_tame β K 1)]
  congr 2
  funext p
  exact (r102_marked_site_exponent_add hb K D s y p).symm

theorem r102_marked_thermal_power_eval (hg : 0≤Γ) (hb : 0<β)
    (K D : Kern) (s y : ℝ) (k : ℕ) :
    (∫ p,(timeMean β 0 p)^k ∂thermalTilt Γ hb (clonePrimalMarkedLikelihoodCenter β K D) s y) =
      (∫ p,Real.exp (siteExponent hb D s y p)*(timeMean β 0 p)^k ∂ringLaw Γ β K) /
        r102MarkedCavityWeight Γ hb K D s y := by
  have := r102_marked_ring_probability hg hb K
  rw [r102_marked_thermal_is_ring hg hb]
  exact reweight_int (f := fun p : History 1 => (timeMean β 0 p)^k) (show Tame (siteExponent hb D s y) from spin_bounded β ((β^2/2) • D) s y)

#print axioms SK.r102_ring_additive_measure
#print axioms SK.r102_marked_last_site_ring
#print axioms SK.r102_marked_last_mass_ring
#print axioms SK.r102_marked_thermal_is_ring
#print axioms SK.r102_marked_cavity_weight_ratio
#print axioms SK.r102_marked_thermal_power_eval
end SK
