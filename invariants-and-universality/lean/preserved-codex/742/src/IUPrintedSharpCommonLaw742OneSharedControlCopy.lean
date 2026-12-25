import IUPrintedSharpCommonLaw742ActualPositiveThreshold

/-! Restriction to one supplied control fiber for the one-shared-
observation clause. The restricted experiment is the same feasible
law and score on the copy. Reuse the public joint-law producer with
trivial controls on that already chosen copy. -/

open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement

namespace InvariantsUniversality.Transport.SharpCommonLaw742

noncomputable section

universe u w
variable {A Z : Type u} [MeasurableSpace A] [MeasurableSpace Z]
variable {P : Setoid A} {L : Setoid Z}
variable {I : Type*}

def composeLawCopies {X : Type u} [MeasurableSpace X] {D : Setoid X}
    (r : BorelRelCopy L P) (s : BorelRelCopy D L) : BorelRelCopy D P :=
  ⟨r.run ∘ s.run, r.b.comp s.b, fun x y => (r.rel (s.run x) (s.run y)).trans (s.rel x y)⟩

/-- Pull back only the parameter in the reward event; no change to
the measures, feasible family, or original local production rule. -/
def localExperimentOnChosenCopy (r : BorelRelCopy L P) (E : LocalExperiment.{u,0} A P) :
    LocalExperiment.{u,0} Z L where
  Space := E.Space
  mSpace := E.mSpace
  cSpace := E.cSpace
  Q := E.Q
  S := pullSuccess E.S r
  p₀ := E.p₀
  p₀Q := E.p₀Q
  prob := E.prob
  localSolve := by
    intro V _ D s T _
    obtain ⟨k,hQ,hInv,hScore⟩ := E.localSolve V D (composeLawCopies r s) T
    refine ⟨k,hQ,hInv,?_⟩
    intro z q hq hAc
    have hSection : JointSection (pullSuccess E.S r) (s.run z) =
        JointSection E.S ((composeLawCopies r s).run z) :=
      pullSuccess_section E.S r (s.run z)
    rw [hSection] at hAc ⊢
    exact hScore z q hq hAc

def unitControlSetoid : Setoid Unit :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩

/-- The printed optimizer conclusion on one already supplied joint
fiber. Each class control becomes constant on the pulled-back problem,
where the public §7.4.1 producer applies in its full actual scope. -/
theorem joint_optimum_from_one_actual_control_fibre {Y : I → Type w}
    [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)} [Countable I] [Nonempty Z]
    (f : Observation Y H P) (prime : PrimeToEquality L)
    (E : I → PrintedUniformExperiment.{u} A P)
    (hControl : FibreControls Y H P f (fun i => (E i).toLocal))
    (r : BorelRelCopy L P)
    (hClass : ∀ i x y, (H i).r (f.eval i (r.run x)) (f.eval i (r.run y))) :
    JointFixedOptimal P L (fun i => (E i).toLocal.Space)
      (fun i => (E i).toLocal.Q) (fun i => (E i).toLocal.S) := by
  let W := fun i => localExperimentOnChosenCopy r (E i).toLocal
  let U : I → Type := fun _ => Unit
  let H₀ : ∀ i, Setoid (U i) := fun _ => unitControlSetoid
  let f₀ : Observation U H₀ L := ⟨fun _ _ => (),fun _ => measurable_const,fun _ _ _ _ => trivial⟩
  have hFibres : JointFiberCarries U H₀ L L :=
    fun _ => ⟨⟨id,measurable_id,fun _ _ => Iff.rfl⟩,fun _ _ _ => trivial⟩
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  have hCtl : FibreControls U H₀ L f₀ W := by
    intro i _
    obtain ⟨T,hT,hCmp⟩ := hControl i (f.eval i (r.run z₀))
    refine ⟨T,hT,?_⟩
    intro z _
    have hSection : JointSection (W i).S z = JointSection (E i).toLocal.S (r.run z) :=
      pullSuccess_section (E i).toLocal.S r z
    simpa only [← hSection] using! hCmp (r.run z) (hClass i z z₀)
  obtain ⟨s,p,hQ,hOpt⟩ :=
    printed_joint_optimal_laws_sufficient U H₀ L L f₀ prime hFibres W hCtl
  refine ⟨composeLawCopies r s,p,hQ,?_⟩
  intro i z
  have hSection : JointSection (W i).S (s.run z) =
      JointSection (E i).toLocal.S ((composeLawCopies r s).run z) :=
    pullSuccess_section (E i).toLocal.S r (s.run z)
  simpa only [hSection] using! hOpt i z

/-- Repeat exactly one observation; unlike an arbitrary family of
maps into copies of the target, every component is literally the
same function. -/
def repeatOneControl {Y : Type w} [MeasurableSpace Y] (H : Setoid Y)
    (f : Observation (fun _ : Unit => Y) (fun _ => H) P) :
    Observation (fun _ : I => Y) (fun _ => H) P :=
  ⟨fun _ => f.eval (),fun _ => f.b (),fun _ => f.respects ()⟩

variable (P)

def AllOriginalSystemsHaveOneSharedOptimum {Z' : Type*} [MeasurableSpace Z']
    (L : Setoid Z') {Y : Type w} [MeasurableSpace Y]
    (H : Setoid Y) (I : Type*) : Prop :=
  ∀ (f : Observation (fun _ : Unit => Y) (fun _ => H) P)
    (E : I → PrintedUniformExperiment.{u} A P),
      FibreControls (fun _ : I => Y) (fun _ => H) P (repeatOneControl H f)
        (fun i => (E i).toLocal) →
      JointFixedOptimal P L (fun i => (E i).toLocal.Space)
        (fun i => (E i).toLocal.Q) (fun i => (E i).toLocal.S)

end

end InvariantsUniversality.Transport.SharpCommonLaw742

#print axioms InvariantsUniversality.Transport.SharpCommonLaw742.joint_optimum_from_one_actual_control_fibre
