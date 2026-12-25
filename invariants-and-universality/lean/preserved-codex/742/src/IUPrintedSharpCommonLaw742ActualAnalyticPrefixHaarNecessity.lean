module

public import PrintedJointOptimalLaws

/-! The literal Haar obstruction in the analytic-target necessity of
§7.4.2. The test classes are the actual Borel prefix relations. An
analytic target is used only through its observation and comparison;
its equivalence graph need not be Borel. -/

public section

open Function Set MeasureTheory MeasurableSpace ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.SharpCommonLaw742

noncomputable section

universe u w
variable {A : Type u} [MeasurableSpace A] [StandardBorelSpace A]
variable {I : Type*} (Y : I → Type w) [∀ i, MeasurableSpace (Y i)]
variable (H : ∀ i, Setoid (Y i)) (P : Setoid A)

/-- Exactly the conclusion for all original experiment systems;
the dependent spaces and budgets are those of §7.4.1. -/
@[expose] def AllOriginalSystemsHaveJointOptimum {Z : Type*} [MeasurableSpace Z]
    (L : Setoid Z) : Prop :=
  ∀ (f : Observation Y H P) (E : I → PrintedUniformExperiment.{u} A P),
    FibreControls Y H P f (fun i => (E i).toLocal) →
    JointFixedOptimal P L (fun i => (E i).toLocal.Space)
      (fun i => (E i).toLocal.Q) (fun i => (E i).toLocal.S)

variable {Y H P} {Z : Type u} [MeasurableSpace Z] {L : Setoid Z}

/-- The actual Borel prefix observation on its unquotiented carrier. -/
def prefixObservation (B : I → Setoid A) (hP : ∀ i a b, P.r a b → (B i).r a b) :
    Observation (fun _ => A) B P :=
  ⟨fun _ => id, fun _ => measurable_id, hP⟩

/-- Build the exact original Haar constructor from the Borel prefix
classes. No class of the analytic target is used as an event. -/
@[expose] def prefixHaarSystem (B : I → Setoid A)
    (hB : ∀ i, MeasurableSet {p : A × A | (B i).r p.1 p.2})
    (hP : ∀ i a b, P.r a b → (B i).r a b)
    (code : A → FairTape) (hcode : Measurable code) (hInj : Injective code) :
    I → PrintedUniformExperiment.{u} A P :=
  fun i =>
    .haar (codeEvent (fun _ => A) B P (prefixObservation B hP) (fun _ => code) i)
      (codeEvent_measurable (fun _ => A) B P (prefixObservation B hP) hB
        (fun _ => code) (fun _ => hcode) (fun _ => hInj) i)
      (fun ⦃_ _⦄ e => codeEvent_invariant (fun _ => A) B P
        (prefixObservation B hP) (fun _ => code) i e)

theorem prefixHaarSystem_toLocal_eq_codedTests (B : I → Setoid A)
    (hB : ∀ i, MeasurableSet {p : A × A | (B i).r p.1 p.2})
    (hP : ∀ i a b, P.r a b → (B i).r a b)
    (code : A → FairTape) (hcode : Measurable code) (hInj : Injective code) (i : I) :
    (prefixHaarSystem B hB hP code hcode hInj i).toLocal =
      codedHaarTests (fun _ => A) B P (prefixObservation B hP) hB
        (fun _ => code) (fun _ => hcode) (fun _ => hInj) i := rfl

/-- One translation by the code of an actual prefix representative has
reward one throughout its analytic control class. If the class is not
hit, use an actual feasible default; no measurable choice across
analytic classes is required. -/
theorem prefixHaarSystem_has_analytic_class_controls
    (f : Observation Y H P) (B : I → Setoid A)
    (hB : ∀ i, MeasurableSet {p : A × A | (B i).r p.1 p.2})
    (hP : ∀ i a b, P.r a b → (B i).r a b)
    (hReflect : ∀ i a b, (H i).r (f.eval i a) (f.eval i b) → (B i).r a b)
    (code : A → FairTape) (hcode : Measurable code) (hInj : Injective code) :
    FibreControls Y H P f (fun i => (prefixHaarSystem B hB hP code hcode hInj i).toLocal) := by
  let E := prefixHaarSystem B hB hP code hcode hInj
  apply controls_from_class_success_one Y H P f (fun i => (E i).toLocal)
  intro i y
  by_cases h : ∃ a : A, (H i).r (f.eval i a) y
  · obtain ⟨a,hA⟩ := h
    obtain ⟨p,hp,hs⟩ := codedHaarTests_success_witness (fun _ => A) B hB P
      (prefixObservation B hP) (fun _ => code) (fun _ => hcode) (fun _ => hInj) i a
    refine ⟨p,hp,?_⟩
    intro b hb
    exact hs b (hReflect i b a ((H i).trans hb ((H i).symm hA)))
  · exact ⟨(E i).toLocal.p₀,(E i).toLocal.p₀Q,fun a ha => (h ⟨a,ha⟩).elim⟩

/-- The analytic-target necessity restricts the same reducing copy
to one class of every actual prefix. Unlike the unrestricted Borel
target necessity in §7.4.1 it never takes analytic classes as tests. -/
theorem common_optimum_forces_joint_Borel_prefix_fibre
    (f : Observation Y H P) (B : I → Setoid A)
    (hB : ∀ i, MeasurableSet {p : A × A | (B i).r p.1 p.2})
    (hReflect : ∀ i a b, (H i).r (f.eval i a) (f.eval i b) → (B i).r a b)
    (hAll : AllOriginalSystemsHaveJointOptimum Y H P L) :
    ∃ r : BorelRelCopy L P, ∀ i x y, (B i).r (r.run x) (r.run y) := by
  have hP (i : I) (a b : A) (h : P.r a b) : (B i).r a b :=
    hReflect i a b (f.respects i a b h)
  obtain ⟨code,hcode,hInj⟩ := measurable_injection_nat_bool_of_countablySeparated A
  let E := prefixHaarSystem B hB hP code hcode hInj
  have hControl := prefixHaarSystem_has_analytic_class_controls f B hB hP hReflect
    code hcode hInj
  have opt := hAll f E hControl
  exact printed_joint_laws_haar_test_necessity (fun _ => A) B hB P L
    (prefixObservation B hP) (fun _ => code) (fun _ => hcode) (fun _ => hInj)
    (fun _ => opt)

/-- The genuine format consumed by the original interval-degree
obstruction: if the joint Borel prefixes have no full source copy
inside a class, these Haar experiments refute the universal optimum. -/
theorem not_all_original_joint_optima_of_no_joint_prefix_fibre
    (f : Observation Y H P) (B : I → Setoid A)
    (hB : ∀ i, MeasurableSet {p : A × A | (B i).r p.1 p.2})
    (hReflect : ∀ i a b, (H i).r (f.eval i a) (f.eval i b) → (B i).r a b)
    (hNo : ¬ ∃ r : BorelRelCopy L P, ∀ i x y, (B i).r (r.run x) (r.run y)) :
    ¬ AllOriginalSystemsHaveJointOptimum Y H P L := by
  intro hAll
  exact hNo (common_optimum_forces_joint_Borel_prefix_fibre f B hB hReflect hAll)

end

end InvariantsUniversality.Transport.SharpCommonLaw742

#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.prefixHaarSystem_has_analytic_class_controls
#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.common_optimum_forces_joint_Borel_prefix_fibre
#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.not_all_original_joint_optima_of_no_joint_prefix_fibre
