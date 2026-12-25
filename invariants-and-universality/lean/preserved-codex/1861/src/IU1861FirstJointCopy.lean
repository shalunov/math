import IU1861FixedRequirements

/-! First two continuous copies of Theorem 18.6.1. All observations,
requirements and piece indices are retained before field selection. -/
open Set Function Filter MeasureTheory MeasurableSpace Topology
open InvariantsUniversality.Chapter18
open InvariantsUniversality.PrimeChain
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal

namespace InvariantsUniversality.PrimeExtension
noncomputable section

universe u v w n p m t p' q k k₀ d

def observationKernel {s : PrimeStageData} {J : Type w} {Y : J → Type u}
    [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}
    (f : Observation Y H s.control) (j : J) : Setoid Cantor :=
  ⟨fun x y => (H j).r (f.eval j x) (f.eval j y),
    ⟨fun _ => (H j).refl _,fun h => (H j).symm h,fun h k => (H j).trans h k⟩⟩

/-- Use the actual chain of prime compositions as both source and
desired degree. The index alternative is fixed over the full second copy. -/
theorem mixed_first_joint_copy
    (a : CountableRank) {J : Type w} [Countable J]
    {Y : J → Type u} [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}
    (f : Observation Y H (originalStage a).control)
    (target : ∀ j, originalDiffuseControl.{u,v} (Classical.choice exists_primeEquivalenceCodeBank)
      a (H j))
    {N : Type n} [Countable N] (obsNative : N → J)
    (A : Chapter1.Common.Problem.{n,0,0,p}
      (fun _ : N => Cantor) (fun i => (observationKernel f (obsNative i)).r) (fun _ => id))
    (hLocal : A.Local (originalStage a).control.r (originalStage a).control.r)
    {P : Type m} [Countable P] (obsLaw : P → J)
    (tasks : P → LocalExperiment Cantor (originalStage a).control)
    (control : ∀ j y, ∃ μ : Measure (tasks j).Space, IsFiniteMeasure μ ∧
      ∀ x, (observationKernel f (obsLaw j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R ≪ μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q, q.val R) = (⨆ q : C, q.val.val R))
    {C : Type t} [Countable C] (obsCompact : C → J)
    (B : ∀ i : C, EndExactCompactField.{0,p',q} (originalStage a).control (observationKernel f (obsCompact i)))
    {Marks : Type*} (obsMark : Marks → J)
    (Event : Marks → Cantor → Set FairTape)
    (mEvent : ∀ i, MeasurableSet {p : Cantor × FairTape | p.2 ∈ Event i p.1})
    (hEvent : ∀ i x y, (observationKernel f (obsMark i)).r x y → Event i x = Event i y)
    {D : Type d} [Countable D] (Q : D → MixedField (originalStage a))
    : ∃ (center : Cantor) (r e : ColumnCube (originalStage a))
      (answer : ∀ i, A.Answer i) (law : ∀ j, Measure (tasks j).Space)
      (quota : ∀ i, (B i).space (Quotient.mk (observationKernel f (obsCompact i)) center) |>.carrier)
      (piece : D → Fin 3),
      let h := r.run ∘ e.run
      (∀ j z, (H j).r (f.eval j center) (f.eval j (r.run z))) ∧
      (∀ i z, answer i ∈ A.good i (h z)) ∧
      (∀ j, law j ∈ (tasks j).Q) ∧
      (∀ j z, law j (JointSection (tasks j).S (h z)) =
        ⨆ q : (tasks j).Q, q.val (JointSection (tasks j).S (h z))) ∧
      (∀ i z v, (B i).c (Quotient.mk _ center) (h z) v ≤
        (B i).g (Quotient.mk _ center) (h z) v (quota i)) ∧
      (∀ i z, EndExactSameMarkedPresentation.{0,k,k₀} (Event i) (mEvent i) (h z) center) ∧
      ∀ i z, (Q i).piece (h z) = piece i := by
  obtain ⟨center,r,joint⟩ := observation_fibre_cube a f target
  obtain ⟨e,ans,law,quota,piece,ha,hl,ho,hq,hm,hp⟩ := joint_requirements_and_indices.{w,n,p,m,t,p',q,k,k₀,d,_,_}
    (observationKernel f) center r joint obsNative A hLocal obsLaw tasks control
    obsCompact B obsMark Event mEvent hEvent Q
  exact ⟨center,r,e,ans,law,quota,piece,joint,ha,hl,ho,hq,hm,hp⟩

end
#print axioms mixed_first_joint_copy
end InvariantsUniversality.PrimeExtension
