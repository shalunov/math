module
public import SKJointWeight
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

open ProbabilityTheory
def annealed (n : ℕ) (Γ β : ℝ) :=
  (disorder n).bind (fun g => gibbsLoops (energy g) Γ β)

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
include hg hb
theorem annealed_prob (n : ℕ) : IsProbabilityMeasure (annealed n Γ β) := by
  constructor
  rw [annealed,Measure.bind_apply (f := fun g : Sample n => gibbsLoops (energy g) Γ β) MeasurableSet.univ
    (((joint_law hg hb).comp energy_meas).aemeasurable)]
  have h (g : Sample n) : gibbsLoops (energy g) Γ β Set.univ = 1 :=
    (gibbs_probability _ hg hb).measure_univ
  simp [h]

theorem annealed_integral {f : History n → ℝ} (hi : Integrable f (annealed n Γ β)) :
    (∫ p, f p ∂annealed n Γ β) =
      ∫ g, (∫ p, f p ∂gibbsLoops (energy g) Γ β) ∂disorder n := by
  let κ : Kernel (Sample n) (History n) :=
    ⟨_,(joint_law hg hb).comp energy_meas⟩
  have q : annealed n Γ β = (κ.comp (Kernel.const Unit (disorder n))) () :=
    Measure.comp_eq_comp_const_apply (κ := κ)
  rw [q] at hi ⊢
  exact Kernel.integral_comp hi

theorem annealed_event {s : Set (History n)} (hs : MeasurableSet s) :
    (annealed n Γ β).real s = ∫ g, (gibbsLoops (energy g) Γ β).real s ∂disorder n := by
  have := annealed_prob hg hb n
  rw [←integral_indicator_one hs,annealed_integral hg hb (f := s.indicator 1) ((integrable_const (1:ℝ)).indicator hs)]
  exact integral_congr_ae (Eventually.of_forall fun g => integral_indicator_one hs)

theorem annealed_le {s : Set (History n)} (hs : MeasurableSet s) {C : ℝ}
    (h : ∀ d : Cube n → ℝ, (gibbsLoops d Γ β).real s ≤ C) :
    (annealed n Γ β).real s ≤ C := by
  rw [annealed_event hg hb hs]
  have hp (g : Sample n) := gibbs_probability (energy g) hg hb
  have q : Measurable (fun g : Sample n => (gibbsLoops (energy g) Γ β).real s) :=
    ((Measure.measurable_coe hs).comp ((joint_law hg hb).comp energy_meas)).ennreal_toReal
  have hi : Integrable (fun g : Sample n => (gibbsLoops (energy g) Γ β).real s) (disorder n) :=
    (integrable_const C).mono' q.aestronglyMeasurable
      (Eventually.of_forall fun g => by rw [Real.norm_of_nonneg measureReal_nonneg];exact h _)
  exact (integral_mono hi (integrable_const C) (fun g => h _)).trans_eq (by simp)

theorem annealed_ae {P : History n → Prop} (hs : MeasurableSet {p | P p})
    (h : ∀ d : Cube n → ℝ, ∀ᵐ p ∂gibbsLoops d Γ β, P p) :
    ∀ᵐ p ∂annealed n Γ β, P p := by
  rw [ae_iff,annealed,Measure.bind_apply (s := {p | ¬P p}) (f := fun g : Sample n => gibbsLoops (energy g) Γ β) hs.compl (((joint_law hg hb).comp energy_meas).aemeasurable)]
  exact (lintegral_congr_ae (g := fun _ => 0)
    (Eventually.of_forall fun g => ae_iff.mp (h (energy g)))).trans lintegral_zero

-- REPORTS
end SK
end
end
#check SK.annealed_prob
#print axioms SK.annealed_prob
#check SK.annealed_integral
#print axioms SK.annealed_integral
#check SK.annealed_event
#print axioms SK.annealed_event
#check SK.annealed_le
#print axioms SK.annealed_le
#check SK.annealed_ae
#print axioms SK.annealed_ae
