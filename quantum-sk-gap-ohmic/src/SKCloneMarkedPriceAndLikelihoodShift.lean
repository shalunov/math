module
public import SKTMinimum
public import SKGridContact
public import SKLLikelihood

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical RealInnerProductSpace
namespace SK
open ScalarCascade SKPressureContact

def clonePrimalMarkedTouch (β : ℝ) (K D : Kern) : Kern := K+(β^2/2) • D

theorem clone_primal_marked_touch_eq (β : ℝ) (K D : Kern) :
    shiftedMark (β^2/4) K D=clonePrimalMarkedTouch β K D := by
  unfold shiftedMark clonePrimalMarkedTouch
  rw [show 2*(β^2/4)=β^2/2 by ring]

def clonePrimalMarkedScalarReference (Γ β : ℝ) (d : ℕ) (K D : Kern)
    (α : Measure ↥Band) (k : ℕ) : ℝ :=
  (d:ℝ)*(scalarPrice Γ β (clonePrimalMarkedTouch β K D) α k-β^2/4*‖D‖^2)

/-- The additive finite-group scalar reference converges to the true
pressure at the original nonzero external mark K. The compensation
uses D itself, not the effective terminal kernel. -/
theorem clone_primal_marked_scalar_reference_contact {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (d : ℕ) (K D : Kern) {α : Measure ↥Band} [IsProbabilityMeasure α]
    (hα : ∀ᵐ x ∂α,0≤x.val)
    (hF : continuumPrice Γ β (shiftedMark (β^2/4) K D) α =
      physicalF Γ β (shiftedMark (β^2/4) K D))
    (hOpt : D∈optimizerSet β (physicalF Γ β) K) :
    Tendsto (clonePrimalMarkedScalarReference Γ β d K D α) atTop
      (𝓝 ((d:ℝ)*envelope β (physicalF Γ β) K)) := by
  change contactValue β (physicalF Γ β) K D=envelope β (physicalF Γ β) K at hOpt
  rw [contactValue,clone_primal_marked_touch_eq] at hOpt
  rw [clone_primal_marked_touch_eq] at hF
  have h := ((continuum_price hg hb (clonePrimalMarkedTouch β K D) hα).sub_const
    (β^2/4*‖D‖^2)).const_mul (d:ℝ)
  rw [hF,hOpt] at h
  exact h

/-- Only a notation for the terminal covariance input of the
one-spin analytic likelihood argument. It is not a physical
substitution for the true diagonal in the window or its pressure. -/
def clonePrimalMarkedLikelihoodCenter (β : ℝ) (K D : Kern) : Kern :=
  D+(2/β^2) • K

theorem clone_primal_marked_likelihood_center_eq {β : ℝ} (hb : 0<β) (K D : Kern) :
    (β^2/2) • clonePrimalMarkedLikelihoodCenter β K D=shiftedMark (β^2/4) K D := by
  rw [clone_primal_marked_touch_eq]
  unfold clonePrimalMarkedLikelihoodCenter clonePrimalMarkedTouch
  rw [smul_add,smul_smul,show (β^2/2)*(2/β^2)=1 by field_simp [hb.ne'],one_smul,add_comm]

private theorem clone_clock_positive_add {P Q : Kern}
    (hP : positiveClock P) (hQ : positiveClock Q) : positiveClock (P+Q) := by
  constructor
  · intro u v
    simp only [inner_add_right,hP.1 u v,hQ.1 u v]
  · intro u
    rw [inner_add_right]
    exact add_nonneg (hP.2 u) (hQ.2 u)

theorem clone_primal_marked_likelihood_center_admissible {β : ℝ}
    (hb : 0<β) {K D : Kern} (hK : positiveClock K)
    {α : Measure ↥Band} {z : ↥Band} (h : AdmissibleTop hb D α z) :
    AdmissibleTop hb (clonePrimalMarkedLikelihoodCenter β K D) α z := by
  refine ⟨h.1,h.2.1,?_⟩
  have hA : positiveClock ((2/β^2) • K) := cone_smul (by positivity) hK
  have e : clonePrimalMarkedLikelihoodCenter β K D-z.val • probeMark hb 0 =
      (D-z.val • probeMark hb 0)+(2/β^2) • K := by
    unfold clonePrimalMarkedLikelihoodCenter
    abel
  rw [e]
  exact clone_clock_positive_add h.2.2 hA

/-- Mark-compatible top obstruction with the existing complete
Pass16 analytic tail proof. The hypothesis is a true continuation hit
at the marked terminal, not transferred from any auxiliary array. -/
theorem clone_primal_marked_continuation_top_le {Γ β s : ℝ} (hg : 0<Γ) (hb : 0<β)
    {K D : Kern} (hK : positiveClock K) {α : Measure ↥Band} [IsProbabilityMeasure α]
    {z : ↥Band} (h : AdmissibleTop hb D α z) (hs : 0≤s)
    (hit : continuationHit hg.le hb (clonePrimalMarkedLikelihoodCenter β K D) s α) :
    z.val≤s :=
  continuation_top_le hg hb (clone_primal_marked_likelihood_center_admissible hb hK h) hs hit

end SK
end
end
#print axioms SK.clone_primal_marked_scalar_reference_contact
#print axioms SK.clone_primal_marked_likelihood_center_eq
#print axioms SK.clone_primal_marked_continuation_top_le
