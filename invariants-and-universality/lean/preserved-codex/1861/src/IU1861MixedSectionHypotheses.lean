import IU1861FirstJointCopy
import IU1861TwoCubes

/-! Original Theorem 18.6.1, Mixed section hypotheses.
return.tex lines 826–861, with the four local requirements at lines 3–35. -/
open Set Function Filter MeasureTheory MeasurableSpace Topology
open InvariantsUniversality.Chapter18
open InvariantsUniversality.PrimeChain
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal

namespace InvariantsUniversality.PrimeExtension
noncomputable section

universe u v w n p m t p' q k k₀ d

/-- One continuous injective Dα reduction. The field alternatives
may vary arbitrarily with the parameter subject to the printed
section hypotheses. All fixed objects are obtained on the very
same map, whose four factors and two last whole cubes are displayed. -/
theorem printed_mixed_section_hypotheses_18_6_1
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
    : ∃ (h : Cantor → Cantor) (center : Cantor) (r e Hμ Cg : ColumnCube (originalStage a))
      (y : D → FieldPoint)
      (answer : ∀ i, A.Answer i) (law : ∀ j, Measure (tasks j).Space)
      (quota : ∀ i, (B i).space (Quotient.mk (observationKernel f (obsCompact i)) center) |>.carrier)
      (piece : D → Fin 3),
      h = r.run ∘ e.run ∘ Hμ.run ∘ Cg.run ∧ Continuous h ∧ Injective h ∧
      (∀ x z, (originalStage a).control.r (h x) (h z) ↔ (originalStage a).control.r x z) ∧
      (∀ x z, rowF (h x) (h z) ↔ rowF x z) ∧
      (∀ x z, changedColumns (h x) (h z) = changedColumns x z) ∧
      (∀ j z, (H j).r (f.eval j center) (f.eval j (h z))) ∧
      (∀ i z, answer i ∈ A.good i (h z)) ∧
      (∀ j, law j ∈ (tasks j).Q) ∧
      (∀ j z, law j (JointSection (tasks j).S (h z)) =
        ⨆ q : (tasks j).Q, q.val (JointSection (tasks j).S (h z))) ∧
      (∀ i z v, (B i).c (Quotient.mk _ center) (h z) v ≤
        (B i).g (Quotient.mk _ center) (h z) v (quota i)) ∧
      (∀ i z, EndExactSameMarkedPresentation.{0,k,k₀} (Event i) (mEvent i) (h z) center) ∧
      (∀ i z, (Q i).piece (r.run (e.run z)) = piece i) ∧
      (∀ i, piece i ≠ 1 → ∀ x ∈ JPCube.cube Hμ.a Hμ.F, y i ∈ (Q i).P (r.run (e.run x))) ∧
      (∀ i, piece i = 1 → ∀ x ∈ JPCube.cube Cg.a Cg.F,
        y i ∈ (Q i).P (r.run (e.run (Hμ.run x)))) ∧
      ∀ i z, y i ∈ (Q i).P (h z) := by
  obtain ⟨center,r,e,answer,law,quota,piece,joint,ha,hl,ho,hq,hm,hp⟩ :=
    mixed_first_joint_copy.{u,v,w,n,p,m,t,p',q,k,k₀,d,_,_} a f target obsNative A hLocal
      obsLaw tasks control obsCompact B obsMark Event mEvent hEvent Q
  obtain ⟨Hμ,Cg,y,validH,validC,member⟩ := mixed_two_cubes r e Q piece hp
  obtain ⟨cont,inj,rel,rows,cols⟩ := four_column_maps r e Hμ Cg
  let last := Hμ.run ∘ Cg.run
  let h := r.run ∘ e.run ∘ Hμ.run ∘ Cg.run
  exact ⟨h,center,r,e,Hμ,Cg,y,answer,law,quota,piece,rfl,cont,inj,rel,rows,cols,
    fun j z => joint j (e.run (last z)),
    fun i z => ha i (last z),hl,fun j z => ho j (last z),
    fun i z => hq i (last z),fun i z => hm i (last z),hp,validH,validC,member⟩

end

#check printed_mixed_section_hypotheses_18_6_1
#print axioms printed_mixed_section_hypotheses_18_6_1
end InvariantsUniversality.PrimeExtension
