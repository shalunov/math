module

public import SKR102MarkedGaussianRingPrior
public import SKGEvaluated

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

variable {Γ β : ℝ} {d m : ℕ}

/-- This row draws independently from the true one-spin ring with the
same fixed K. The Gaussian integration itself still uses the literal
unmarked row covariance formula because that formula is pointwise in
the realized paths and independent of their sampling reference. -/
theorem r102_marked_gaussian_row_mass (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (Y : GramPoint→ℝ) (x : Fin d→GramPoint)
    (h : ∀i,admissiblePoint hb (x i)) :
    (∫ p, (∫ z,gWeight hb Y ((x,p),z) ∂gaussianReal 0 1)
        ∂iidPaths (ringLaw Γ β K) d) =
      ∏ i,r102MarkedCavityWeight Γ hb K (x i).2 (gramRadius (x i)) (Y (x i)) := by
  have := r102_marked_ring_probability hg hb K
  have E (p : Fin d→History 1) :
      (∫ z,gWeight hb Y ((x,p),z) ∂gaussianReal 0 1) = gMass hb Y (x,p) :=
    g_mass_identity hb Y (x,p) h
  simp_rw [E]
  change (∫ p,∏ i, Real.exp (siteExponent hb (x i).2 (gramRadius (x i)) (Y (x i)) (p i))
    ∂Measure.pi (fun _ : Fin d=>ringLaw Γ β K))=_
  exact integral_fintype_prod_eq_prod
    (fun i p=>Real.exp (siteExponent hb (x i).2 (gramRadius (x i)) (Y (x i)) p))

theorem r102_marked_cavity_weight_positive (hg : 0≤Γ) (hb : 0<β)
    (K D : Kern) (s y : ℝ) : 0<r102MarkedCavityWeight Γ hb K D s y := by
  have := r102_marked_ring_probability hg hb K
  exact expo_pos (spin_bounded β ((β^2/2) • D) s y)

def r102MarkedGaussianThermalGain (Γ : ℝ) (hb : 0<β) (K : Kern)
    (Y : GramPoint→ℝ) (x : Fin d→GramPoint) (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :=
  F (gramPanel hb x)*∏ i : Fin d,
    ∫ p,(timeMean β 0 p)^(Finset.univ.filter (fun j : Fin m=>l j=i)).card
      ∂thermalTilt Γ hb (clonePrimalMarkedLikelihoodCenter β K (x i).2)
        (gramRadius (x i)) (Y (x i))

/-- The actual Gaussian weight and marked sampled site signals evaluate
to the product of the exact shifted thermal moments, for every word
(including repeated labels and empty words), under the same K. -/
theorem r102_marked_gaussian_row_moment (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (Y : GramPoint→ℝ) (x : Fin d→GramPoint)
    (h : ∀i,admissiblePoint hb (x i)) (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :
    (∫ p, (∫ z,gWeight hb Y ((x,p),z) ∂gaussianReal 0 1)*gMark hb l F (x,p)
        ∂iidPaths (ringLaw Γ β K) d) =
      (∏ i,r102MarkedCavityWeight Γ hb K (x i).2 (gramRadius (x i)) (Y (x i)))*
        r102MarkedGaussianThermalGain Γ hb K Y x l F := by
  have := r102_marked_ring_probability hg hb K
  let k := fun i => (Finset.univ.filter fun a => l a = i).card
  let c := fun i => siteExponent hb (x i).2 (gramRadius (x i)) (Y (x i))
  let W := fun i => r102MarkedCavityWeight Γ hb K (x i).2 (gramRadius (x i)) (Y (x i))
  let P := fun i (p : History 1) => Real.exp (c i p)*(timeMean β 0 p)^(k i)
  have E (p : Fin d→History 1) :
      (∫ z,gWeight hb Y ((x,p),z) ∂gaussianReal 0 1) = gMass hb Y (x,p) :=
    g_mass_identity hb Y (x,p) h
  have r (p : Fin d→History 1) :
      gMass hb Y (x,p)*gMark hb l F (x,p)=F (gramPanel hb x)*∏ i,P i (p i) := by
    rw [gMark,gMass,mul_left_comm,cloneOriginalSiteMoment,
      ← Finset.prod_fiberwise' Finset.univ l (fun i => timeMean β 0 (p i))]
    simp only [Finset.prod_const,← Finset.prod_mul_distrib]
    rfl
  simp_rw [E,r]
  rw [integral_const_mul,iidPaths,integral_fintype_prod_eq_prod P,r102MarkedGaussianThermalGain,
    mul_left_comm,←Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _=>?_
  change _ = W i*(∫ p,(timeMean β 0 p)^(k i) ∂thermalTilt Γ hb
    (clonePrimalMarkedLikelihoodCenter β K (x i).2) (gramRadius (x i)) (Y (x i)))
  rw [r102_marked_thermal_power_eval hg hb]
  exact (mul_div_cancel₀ _ (r102_marked_cavity_weight_positive hg hb K (x i).2
    (gramRadius (x i)) (Y (x i))).ne').symm

theorem r102_marked_gaussian_word_normalized (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (Y : GramPoint→ℝ) (x : Fin d→GramPoint)
    (h : ∀i,admissiblePoint hb (x i)) (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ) :
    (∫ p, (∫ z,gWeight hb Y ((x,p),z) ∂gaussianReal 0 1)*gMark hb l F (x,p)
        ∂iidPaths (ringLaw Γ β K) d) /
      (∫ p, (∫ z,gWeight hb Y ((x,p),z) ∂gaussianReal 0 1)
        ∂iidPaths (ringLaw Γ β K) d) =
      r102MarkedGaussianThermalGain Γ hb K Y x l F := by
  rw [r102_marked_gaussian_row_moment hg hb K Y x h,
    r102_marked_gaussian_row_mass hg hb K Y x h]
  have Z : 0<∏ i,r102MarkedCavityWeight Γ hb K (x i).2 (gramRadius (x i)) (Y (x i)) :=
    Finset.prod_pos (fun i _=>r102_marked_cavity_weight_positive hg hb K _ _ _)
  exact mul_div_cancel_left₀ _ Z.ne'

#print axioms SK.r102_marked_gaussian_row_mass
#print axioms SK.r102_marked_gaussian_row_moment
#print axioms SK.r102_marked_gaussian_word_normalized
end SK
