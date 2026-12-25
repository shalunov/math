import IU1861JointTuple

/-! All four physical roles of return.tex lines 3–35. Carry the
parameter-varying piece of every extra field through the same smooth
tuple that fixes the original answers. -/
open Set Function Filter MeasureTheory MeasurableSpace Topology
open InvariantsUniversality.Chapter18
open InvariantsUniversality.PrimeChain
open InvariantsUniversality.Transport.JointOptimalLaws
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical Topology ENNReal

namespace InvariantsUniversality.PrimeExtension
noncomputable section

universe u v w n p m t p' q k k₀ d

/-- On the first genuine fibre copy, retain all local answers and
all piece indices on a single further continuous column copy. -/
theorem joint_requirements_and_indices {s : PrimeStageData}
    {J : Type w} (K : J → Setoid Cantor) (center : Cantor) (r : ColumnCube s)
    (hr : ∀ j z, (K j).r center (r.run z))
    {N : Type n} [Countable N] (obsNative : N → J)
    (A : Chapter1.Common.Problem.{n,0,0,p}
      (fun _ : N => Cantor) (fun i => (K (obsNative i)).r) (fun _ => id))
    (hLocal : A.Local s.control.r s.control.r)
    {P : Type m} [Countable P] (obsLaw : P → J)
    (tasks : P → LocalExperiment Cantor s.control)
    (control : ∀ j y, ∃ μ : Measure (tasks j).Space, IsFiniteMeasure μ ∧
      ∀ x, (K (obsLaw j)).r x y →
        let R := JointSection (tasks j).S x
        let C := {q : (tasks j).Q // q.val.restrict R ≪ μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q, q.val R) = (⨆ q : C, q.val.val R))
    {C : Type t} [Countable C] (obsCompact : C → J)
    (B : ∀ i : C, EndExactCompactField.{0,p',q} s.control (K (obsCompact i)))
    {Marks : Type*} (obsMark : Marks → J)
    (Event : Marks → Cantor → Set FairTape)
    (mEvent : ∀ i, MeasurableSet {p : Cantor × FairTape | p.2 ∈ Event i p.1})
    (hEvent : ∀ i x y, (K (obsMark i)).r x y → Event i x = Event i y)
    {D : Type d} [Countable D] (Q : D → MixedField s)
    : ∃ (e : ColumnCube s) (answer : ∀ i, A.Answer i)
      (law : ∀ j, Measure (tasks j).Space)
      (quota : ∀ i, (B i).space (Quotient.mk (K (obsCompact i)) center) |>.carrier)
      (piece : D → Fin 3),
      let h := r.run ∘ e.run
      (∀ i z, answer i ∈ A.good i (h z)) ∧
      (∀ j, law j ∈ (tasks j).Q) ∧
      (∀ j z, law j (JointSection (tasks j).S (h z)) =
        ⨆ q : (tasks j).Q, q.val (JointSection (tasks j).S (h z))) ∧
      (∀ i z v, (B i).c (Quotient.mk _ center) (h z) v ≤
        (B i).g (Quotient.mk _ center) (h z) v (quota i)) ∧
      (∀ i z, EndExactSameMarkedPresentation.{0,k,k₀} (Event i) (mEvent i) (h z) center) ∧
      ∀ i z, (Q i).piece (h z) = piece i := by
  let _ : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let _ : PolishSpace Cantor := PolishSpace.mk
  let H (i : N) := Chapter1.Common.classOf (K (obsNative i)).r center
  let U (i : N) : Type p := A.carrier i (H i)
  let _ : ∀ i, MeasurableSpace (U i) := fun i => A.ms i (H i)
  let _ : ∀ i, StandardBorelSpace (U i) := fun i => A.std i (H i)
  have loc (i : N) : ∃ u : Cantor → U i, Measurable u ∧
      (∀ x y, s.control.r x y → u x = u y) ∧ ∀ z, (u z).val ∈ A.good i (r.run z) :=
    hLocal i r.run ⟨r.cont.measurable,fun x y => (r.rel x y).symm⟩ center
      (fun z => (K (obsNative i)).symm (hr (obsNative i) z))
  choose u mu iu vu using loc
  let Cq (i : C) := Quotient.mk (K (obsCompact i)) center
  have hGraph : MeasurableSet {p : Cantor × Cantor | s.control.r p.1 p.2} :=
    s.ideal.diff_code_borel s.borel
  have hC (i : C) := (B i).local_on_class center s.control hGraph.analyticSet
    r.run r.cont.measurable (fun x y h => (r.rel x y).mpr h) (hr (obsCompact i))
  choose b mb ib vb using hC
  choose e me ie using fun i =>
    measurable_injection_nat_bool_of_countablySeparated (α := U i)
  choose eC meC ieC using fun i =>
    measurable_injection_nat_bool_of_countablySeparated (α := ((B i).space (Cq i)).carrier)
  obtain ⟨idx,mIdx,iIdx⟩ := measurable_injection_nat_bool_of_countablySeparated (Fin 3)
  let tag (i : D) := (Q i).piece ∘ r.run
  let obs : (N ⊕ C) ⊕ D → Cantor → Cantor :=
    Sum.elim (Sum.elim (fun i z => e i (u i z)) (fun i z => eC i (b i z)))
      (fun i z => idx (tag i z))
  have mo (i : (N ⊕ C) ⊕ D) : Measurable (obs i) := by
    rcases i with (i|i)|i
    · exact (me i).comp (mu i)
    · exact (meC i).comp (mb i)
    · exact mIdx.comp ((Q i).piece_borel.comp r.cont.measurable)
  have io (i : (N ⊕ C) ⊕ D) (x y : Cantor) (h : s.ideal.Rel x y) : obs i x = obs i y := by
    rcases i with (i|i)|i
    · exact congrArg (e i) (iu i x y h)
    · exact congrArg (eC i) (ib i x y h)
    · exact congrArg idx ((Q i).piece_invariant _ _ ((r.rel x y).mpr h))
  have ctr (j : P) : ∃ μ : Measure (tasks j).Space, IsFiniteMeasure μ ∧
      ∀ z,
        let R := JointSection (tasks j).S (r.run z)
        let C := {q : (tasks j).Q // q.val.restrict R ≪ μ}
        Nonempty C ∧ (⨆ q : (tasks j).Q, q.val R) = (⨆ q : C, q.val.val R) := by
    obtain ⟨μ,hμ,hc⟩ := control j center
    exact ⟨μ,hμ,fun z => hc (r.run z) ((K (obsLaw j)).symm (hr (obsLaw j) z))⟩
  obtain ⟨l,law,fixed,feas,best⟩ := joint_tuple_column_copy r obs mo io tasks ctr
  let z₀ : Cantor := fun _ => false
  refine ⟨l,fun i => (u i (l.run z₀)).val,law,fun i => b i (l.run z₀),
    fun i => tag i (l.run z₀),?_,feas,best,?_,?_,?_⟩
  · intro i z
    have eq : u i (l.run z₀) = u i (l.run z) := ie i (fixed (.inl (.inl i)) z₀ z)
    change (u i (l.run z₀)).val ∈ A.good i (r.run (l.run z))
    rw [eq]
    exact vu i (l.run z)
  · intro i z v
    have eq : b i (l.run z₀) = b i (l.run z) := ieC i (fixed (.inl (.inr i)) z₀ z)
    change _ ≤ (B i).g (Cq i) (r.run (l.run z)) v (b i (l.run z₀))
    rw [eq]
    exact vb i (l.run z) v
  · intro i z
    exact endExact_sameMarkedPresentation_of_equal_event (Event i) (mEvent i)
      (hEvent i _ _ (hr (obsMark i) (l.run z))).symm
  · intro i z
    exact iIdx (fixed (.inr i) z z₀)

end

#print axioms joint_requirements_and_indices
end InvariantsUniversality.PrimeExtension
