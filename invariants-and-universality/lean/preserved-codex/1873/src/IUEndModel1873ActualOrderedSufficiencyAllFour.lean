import IUEndModel1873ActualJOneOrderedRefinement
import IUEndJointArrowNativeEquivalence1871

open Set Function MeasureTheory ProbabilityTheory Ordinal Order
open scoped Classical ENNReal Topology

namespace InvariantsUniversality.EndModel
open Chapter4.Interval Chapter4.FiberTests Chapter18
open Transport.JointOptimalLaws Transport.SimultaneousImprovement
open HomogeneousHost GregoryFragment GregoryPairs

universe u v w f y x p m t q k k₀ l r s

/-- The four original requirements read on a single supplied reduction,
with the original class center retained for quotas and marked powers. -/
def Original1873FourAnswersOn
    {b : Ordinal.{u}} (B : InstantiatedPrintedIntervalTheorem b)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type y} (E : Setoid X) {J : Type v} (K : J → Setoid X)
    (D : JointArrowNativeTests.{u,v,f,x,p,m,t,q,k,l} B E K univ) (center : X)
    (g : Y → X) : Prop :=
  let := upgradeStandardBorel X
  (∀ j z, (K j).r center (g z)) ∧
  (∀ i, ∃ answer : D.problem.Answer i, ∀ z, answer ∈ D.problem.good i (g z)) ∧
  (∀ i, ∃ π ∈ (D.experiment i).Q, ∀ z, π (JointSection (D.experiment i).S (g z)) =
    ⨆ q : (D.experiment i).Q, q.val (JointSection (D.experiment i).S (g z))) ∧
  (∀ i, ∃ d : ((D.quota i).space (Quotient.mk (K (D.compactIndex i)) center)).carrier,
    ∀ z v, (D.quota i).c (Quotient.mk _ center) (g z) v ≤
      (D.quota i).g (Quotient.mk _ center) (g z) v d) ∧
  ∀ i z, D.event i (g z) = D.event i center ∧
    EndExactSameMarkedPresentation.{f,k,k₀} (D.event i) (D.mEvent i) (g z) center

theorem original1873_four_answers_precompose
    {b : Ordinal.{u}} (B : InstantiatedPrintedIntervalTheorem b)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type y} {Z : Type*} (E : Setoid X) {J : Type v} (K : J → Setoid X)
    (D : JointArrowNativeTests.{u,v,f,x,p,m,t,q,k,l} B E K univ) (center : X)
    {g : Y → X} (h : Original1873FourAnswersOn.{u,v,f,y,x,p,m,t,q,k,k₀,l} B E K D center g)
    (e : Z → Y) :
    Original1873FourAnswersOn.{u,v,f,_,x,p,m,t,q,k,k₀,l} B E K D center (g ∘ e) := by
  let := upgradeStandardBorel X
  obtain ⟨joint,native,law,quota,marked⟩ := h
  refine ⟨fun i z => joint i (e z),?_,?_,?_,fun i z => marked i (e z)⟩
  · intro i
    obtain ⟨v,hv⟩ := native i
    exact ⟨v,fun z => hv (e z)⟩
  · intro i
    obtain ⟨π,hπ,hopt⟩ := law i
    exact ⟨π,hπ,fun z => hopt (e z)⟩
  · intro i
    obtain ⟨d,hd⟩ := quota i
    exact ⟨d,fun z v => hd (e z) v⟩

/-- Printed sufficiency: only J_a ≤_B E, not a reduction back to J_a.
The four original answers are fixed first on the canonical J₁-copy;
only then is the same image refined by the actual ordered arrow. -/
theorem original1873_all_four_and_ordered_sufficiency
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0 < a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]
    {J : Type v} [Countable J] {I : Type w} {Tgt : I → Type s}
    [∀ i, MeasurableSpace (Tgt i)] [∀ i, Nonempty (Tgt i)]
    (S T : I → Set J) (Q : ∀ i, Chapter1.Relation (Tgt i)) (hQ : ∀ i y, Q i y y)
    (E : Setoid X) (F : Setoid Y)
    (up : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel E.r)
    (hpass : ∀ j, CutAdmissible (a := a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
      Chapter1.cut j univ < a)
    (mF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (Fbelow : PrintedInjectiveFirstJumpReduction F) (pin : PrintedFirstJumpLiteralPosetPinned F)
    (K : J → Setoid X) (mK : ∀ i, AnalyticBorelGraph (K i).r)
    (cK : ∀ i a b, E.r a b → (K i).r a b)
    (rule : Chapter1.satisfiesKernelRules S T Q (fun i => (K i).r))
    (D : JointArrowNativeTests.{u,v,f,x,p,m,t,q,k,l}
      (instantiatedPrintedIntervalTheorem 1
        (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))) E K univ)
    {O : Type r} [Countable O] {Value : O → Type*}
    [∀ i, MeasurableSpace (Value i)] [∀ i, StandardBorelSpace (Value i)]
    (read : ∀ i, PairApart E → Value i) (mRead : ∀ i, Measurable (read i))
    (inv : ∀ i (p q : PairApart E), E.r p.val.1 q.val.1 →
      E.r p.val.2 q.val.2 → read i p = read i q) :
    ∃ (center : X) (g : Y → X), Measurable g ∧
      ∃ red : ∀ a b, F.r a b ↔ E.r (g a) (g b),
        Original1873FourAnswersOn.{u,v,f,y,x,p,m,t,q,k,k₀,l}
          (instantiatedPrintedIntervalTheorem 1
            (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))) E K D center g ∧
        ∀ i (p q : PairApart F), read i (hostPairMap E F g red p) =
          read i (hostPairMap E F g red q) := by
  let := upgradeStandardBorel X
  let oneLe : (1 : Ordinal.{u}) ≤ a := Order.one_le_iff_pos.mpr ha
  let B := instantiatedPrintedIntervalTheorem 1 (countableOrdinalDown hc oneLe)
  let _ := D.nativeCount
  let _ := D.lawCount
  let _ := D.compactCount
  have pass : ∀ j, CutAdmissible (a := a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
      Chapter1.cut j univ + 1 ≤ a := by
    intro j hj
    exact Order.add_one_le_of_lt (hpass j hj)
  obtain ⟨center,g,b,d,c,mg,gRel,Joint,native,lawQ,lawOpt,quota,marked⟩ :=
    endExact_printed_passing_all_four hc (show (0 : Ordinal.{u}) < 1 from zero_lt_one)
      oneLe S T Q hQ E up pass K mK cK rule (fun i => (D.nativeIndex i).val) D.problem D.localTest
      (fun i => (D.lawIndex i).val) D.experiment D.control (fun i => (D.compactIndex i).val) D.quota (fun i => (D.markIndex i).val) D.event D.mEvent D.markClass
  obtain ⟨i,mi,iRel⟩ := (B.initial 1 zero_lt_one le_rfl).1
  let h := g ∘ i
  have mh : Measurable h := mg.comp mi
  have hRel (x y : (FS B.L 1).carrier) :
      (FS B.L 1).rel x y ↔ E.r (h x) (h y) := (iRel x y).trans (gRel (i x) (i y))
  obtain ⟨e,me,eRel⟩ := literalInjectiveFirstJump_to_printedFS_one B.L
  obtain ⟨f,mf,fr⟩ := Fbelow
  have below : Chapter1.Reduces F.r (FS B.L 1).rel :=
    ⟨e ∘ f,me.comp mf,fun x y => (fr x y).trans (eRel (f x) (f y))⟩
  obtain ⟨k,mk,red,flat⟩ := original1873_ordered_refinement_of_one_fixed_J1_copy B.L
    E F mF below pin h mh hRel read mRead inv
  refine ⟨center,h ∘ k,mh.comp mk,red,?_,flat⟩
  refine ⟨fun j z => Joint j (i (k z)),fun j => ⟨b j,fun z => native j (i (k z))⟩,
    fun j => ⟨d j,lawQ j,fun z => lawOpt j (i (k z))⟩,
    fun j => ⟨c j,fun z v => quota j (i (k z)) v⟩,?_⟩
  intro j z
  exact ⟨(D.markClass j _ _ (Joint (D.markIndex j) (i (k z)))).symm,marked j (i (k z))⟩

#print axioms original1873_all_four_and_ordered_sufficiency

end InvariantsUniversality.EndModel
