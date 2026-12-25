import IUPrintedSharpCommonLaw742ArbitraryPresentations

/-! Corollary 7.4.3, first assertion. Restrict the quantifier over the
original experiment constructors to the translation test with two fair
marginals. Observations and class controls are unchanged. -/

open Set Function MeasureTheory MeasurableSpace
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SharpCommonLaw742

namespace InvariantsUniversality.Transport.Diffuse743

noncomputable section

universe u v w
variable {A : Type u} [MeasurableSpace A] {P : Setoid A}
variable {I : Type v} {Y : I → Type w} [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}

/-- Exactly the public Haar constructor. Its local score tests the
difference of the two tapes with both marginals fixed to fair Haar. -/
def isOriginalHaar : PrintedUniformExperiment A P → Prop
  | .haar _ _ _ => True
  | _ => False

def HaarOptimumAlong (f : Observation Y H P) {Z : Type*} [MeasurableSpace Z]
    (L : Setoid Z) : Prop :=
  ∀ E : I → PrintedUniformExperiment A P, (∀ i, isOriginalHaar (E i)) →
    FibreControls Y H P f (fun i => (E i).toLocal) →
    JointFixedOptimal P L (fun i => (E i).toLocal.Space)
      (fun i => (E i).toLocal.Q) (fun i => (E i).toLocal.S)

def AllHaarSystemsHaveJointOptimum (Y : I → Type w) [∀ i, MeasurableSpace (Y i)]
    (H : ∀ i, Setoid (Y i)) (P : Setoid A) {Z : Type*} [MeasurableSpace Z]
    (L : Setoid Z) : Prop :=
  ∀ f : Observation Y H P, HaarOptimumAlong f L

def AllHaarSystemsHaveOneSharedOptimum (P : Setoid A) {Z : Type*} [MeasurableSpace Z]
    (L : Setoid Z) {V : Type w} [MeasurableSpace V] (H : Setoid V) (I : Type v) : Prop :=
  ∀ f : Observation (fun _ : Unit => V) (fun _ => H) P,
    HaarOptimumAlong (repeatOneControl (I := I) H f) L

theorem pullOriginalExperiment_isHaar {B : Type*} [MeasurableSpace B] {D : Setoid B}
    (r : BorelRelCopy D P) (E : PrintedUniformExperiment A P) :
    isOriginalHaar (pullOriginalExperiment r E) ↔ isOriginalHaar E := by
  cases E <;> exact Iff.rfl

theorem haarOptimumAlong_of_reductions {B Z W : Type*}
    [MeasurableSpace B] [MeasurableSpace Z] [MeasurableSpace W]
    {D : Setoid B} {L : Setoid Z} {K : Setoid W}
    (r : BorelRelCopy D P) (s : BorelRelCopy K L) (f : Observation Y H P)
    (h : HaarOptimumAlong (pullOriginalObservation r f) L) :
    HaarOptimumAlong f K := by
  intro E hE c
  exact readOriginalJointOptimum r s E
    (h (fun i => pullOriginalExperiment r (E i))
      (fun i => (pullOriginalExperiment_isHaar r (E i)).mpr (hE i))
      (pullOriginalExperiment_fibreControls r f E c))

/-- Only Borel prefixes are coded into the tape. The given targets need
no Borel graph. The type levels here are the actual diagram and FS levels. -/
theorem haarOptimumAlong_forces_joint_prefix {X : Type 1} [MeasurableSpace X]
    [StandardBorelSpace X] {D : Setoid X} {Z : Type} [MeasurableSpace Z] {L : Setoid Z}
    (f : Observation Y H D) (B : I → Setoid X)
    (hB : ∀ i, MeasurableSet {p : X × X | (B i).r p.1 p.2})
    (hReflect : ∀ i x y, (H i).r (f.eval i x) (f.eval i y) → (B i).r x y)
    (h : HaarOptimumAlong f L) :
    ∃ r : BorelRelCopy L D, ∀ i x y, (B i).r (r.run x) (r.run y) := by
  have hD (i : I) (x y : X) (e : D.r x y) : (B i).r x y :=
    hReflect i x y (f.respects i x y e)
  obtain ⟨code,mc,ic⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let E := prefixHaarSystem B hB hD code mc ic
  have hE : ∀ i, isOriginalHaar (E i) := fun _ => trivial
  have opt := h E hE (prefixHaarSystem_has_analytic_class_controls f B hB hD hReflect code mc ic)
  obtain ⟨r,hr⟩ := printed_joint_laws_haar_test_necessity (fun _ => X) B hB D (lawLift L)
    (prefixObservation B hD) (fun _ => code) (fun _ => mc) (fun _ => ic)
    (fun _ => jointFixedOptimal_lawLift_iff.mpr opt)
  exact ⟨lowerLawCopy r, fun i x y => hr i (.up x) (.up y)⟩

end

#print axioms pullOriginalExperiment_isHaar
#print axioms haarOptimumAlong_of_reductions
#print axioms haarOptimumAlong_forces_joint_prefix

end InvariantsUniversality.Transport.Diffuse743
