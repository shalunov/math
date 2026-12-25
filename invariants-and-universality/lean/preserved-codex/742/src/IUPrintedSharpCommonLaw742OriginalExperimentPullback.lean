import IUPrintedSharpCommonLaw742FullPrintedJoin

/-! The pullback in the last sentence of §7.4.2, before any optimal copy
is known. Only the parameter of the reward is precomposed. -/

open Set Function MeasureTheory
open scoped ENNReal
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement

namespace InvariantsUniversality.Transport.SharpCommonLaw742

noncomputable section

universe u v w
variable {A : Type u} {B : Type v} [MeasurableSpace A] [MeasurableSpace B]
variable {P : Setoid A} {D : Setoid B} (r : BorelRelCopy D P)

/-- The original constructors with the very same output spaces, marginals,
band, witness and Haar operation. The reduction acts on the parameter. -/
def pullOriginalExperiment (E : PrintedUniformExperiment A P) :
    PrintedUniformExperiment B D := by
  cases E with
  | first X Y S mS hS C μ p pC pμ =>
    exact .first X Y (pullSuccess S r) (pullSuccess_measurable S mS r)
      (fun ⦃_ _⦄ e => pullSuccess_invariant S hS r e) C μ p pC pμ
  | two X Y S mS hS μ ν hd =>
    exact .two X Y (pullSuccess S r) (pullSuccess_measurable S mS r)
      (fun ⦃_ _⦄ e => pullSuccess_invariant S hS r e) μ ν
      (fun b => by rw [pullSuccess_section]; exact hd (r.run b))
  | haar S mS hS =>
    exact .haar (pullSuccess S r) (pullSuccess_measurable S mS r)
      (fun ⦃_ _⦄ e => pullSuccess_invariant S hS r e)

/-- Identify the two types of measures. Each branch is the identity,
including the law on the pair of tapes in the Haar case. -/
def readOriginalLaw (E : PrintedUniformExperiment A P) :
    Measure (pullOriginalExperiment r E).toLocal.Space ≃ Measure E.toLocal.Space := by
  cases E <;> exact Equiv.refl _

theorem readOriginalLaw_feasible (E : PrintedUniformExperiment A P)
    (p : Measure (pullOriginalExperiment r E).toLocal.Space) :
    readOriginalLaw r E p ∈ E.toLocal.Q ↔ p ∈ (pullOriginalExperiment r E).toLocal.Q := by
  cases E <;> exact Iff.rfl

theorem readOriginalLaw_reward (E : PrintedUniformExperiment A P)
    (p : Measure (pullOriginalExperiment r E).toLocal.Space) (b : B) :
    readOriginalLaw r E p (JointSection E.toLocal.S (r.run b)) =
      p (JointSection (pullOriginalExperiment r E).toLocal.S b) := by
  cases E <;> rfl

theorem pullOriginalExperiment_supremum (E : PrintedUniformExperiment A P) (b : B) :
    (⨆ q : (pullOriginalExperiment r E).toLocal.Q,
      q.val (JointSection (pullOriginalExperiment r E).toLocal.S b)) =
    ⨆ q : E.toLocal.Q, q.val (JointSection E.toLocal.S (r.run b)) := by
  cases E <;> rfl

variable {I : Type*} {Y : I → Type w} [∀ i, MeasurableSpace (Y i)]
variable {H : ∀ i, Setoid (Y i)}

def pullOriginalObservation (f : Observation Y H P) : Observation Y H D :=
  ⟨fun i => f.eval i ∘ r.run, fun i => (f.b i).comp r.b,
    fun i x y h => f.respects i _ _ ((r.rel x y).mpr h)⟩

/-- Unfold one index and one class of the public FibreControls predicate. -/
def originalClassControl (f : Observation Y H P) (i : I) (y : Y i)
    (E : PrintedUniformExperiment A P) : Prop :=
  ∃ T : Measure E.toLocal.Space, IsFiniteMeasure T ∧
    ∀ a, (H i).r (f.eval i a) y →
      let R := JointSection E.toLocal.S a
      let controlled := {q : E.toLocal.Q // q.val.restrict R ≪ T}
      Nonempty controlled ∧
      (⨆ q : E.toLocal.Q, q.val R) = (⨆ q : controlled, q.val.val R)

/-- The original finite control is used unchanged for every target class.
This also preserves nonemptiness and the controlled supremum. -/
theorem pullOriginalExperiment_fibreControls (f : Observation Y H P)
    (E : I → PrintedUniformExperiment A P)
    (c : FibreControls Y H P f (fun i => (E i).toLocal)) :
    FibreControls Y H D (pullOriginalObservation r f)
      (fun i => (pullOriginalExperiment r (E i)).toLocal) := by
  intro i y
  have h : originalClassControl f i y (E i) := c i y
  change originalClassControl (pullOriginalObservation r f) i y (pullOriginalExperiment r (E i))
  generalize E i = e at h ⊢
  cases e <;> obtain ⟨T,hT,hc⟩ := h <;>
    exact ⟨T,hT,fun b hb => hc (r.run b) hb⟩

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
variable {L : Setoid Z} {K : Setoid W}

/-- Read back all the optimal laws through one composite reduction
W → Z → B → A. Neither this map nor the supplied copy depends on i. -/
theorem readOriginalJointOptimum (s : BorelRelCopy K L)
    (E : I → PrintedUniformExperiment A P)
    (h : JointFixedOptimal D L (fun i => (pullOriginalExperiment r (E i)).toLocal.Space)
        (fun i => (pullOriginalExperiment r (E i)).toLocal.Q)
        (fun i => (pullOriginalExperiment r (E i)).toLocal.S)) :
    JointFixedOptimal P K (fun i => (E i).toLocal.Space)
      (fun i => (E i).toLocal.Q) (fun i => (E i).toLocal.S) := by
  obtain ⟨t,p,hp,ho⟩ := h
  let u : BorelRelCopy K P :=
    ⟨r.run ∘ t.run ∘ s.run, r.b.comp (t.b.comp s.b),
      fun x y => (r.rel _ _).trans ((t.rel _ _).trans (s.rel x y))⟩
  refine ⟨u, fun i => readOriginalLaw r (E i) (p i),
    fun i => (readOriginalLaw_feasible r (E i) (p i)).mpr (hp i), ?_⟩
  intro i x
  exact (readOriginalLaw_reward r (E i) (p i) (t.run (s.run x))).trans
    ((ho i (s.run x)).trans (pullOriginalExperiment_supremum r (E i) (t.run (s.run x))))

end

#print axioms pullOriginalExperiment
#print axioms readOriginalLaw_feasible
#print axioms readOriginalLaw_reward
#print axioms pullOriginalExperiment_supremum
#print axioms pullOriginalExperiment_fibreControls
#print axioms readOriginalJointOptimum

end InvariantsUniversality.Transport.SharpCommonLaw742
