import IUEndModel1873ActualWholeCutSingletonObstruction
import IUEndModel1873ActualOrderedSufficiencyAllFour
import IUEndModel1873ActualCanonicalHostForcesPinning

open Set Function MeasureTheory Ordinal Order
open scoped Classical

namespace InvariantsUniversality.EndModel
open Chapter4.Interval Chapter4.FiberTests Chapter18
open HomogeneousHost GregoryFragment GregoryPairs

universe u v w f y x p m t q k k₀ l r s b

/-- The literal universal quantifier in (1): the observed family and
four local requirement families come first, then every countable
ordered test family, then one F-copy for all of them. -/
def Original1873EverySystemHasOneOrderedCopy
    (B : InstantiatedPrintedIntervalTheorem (1 : Ordinal.{u}))
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type y} [MeasurableSpace Y] {J : Type v}
    {I : Type w} {Tgt : I → Type s} [∀ i, MeasurableSpace (Tgt i)]
    (S T : I → Set J) (Q : ∀ i, Chapter1.Relation (Tgt i))
    (E : Setoid X) (F : Setoid Y) : Prop :=
  ∀ (K : J → Setoid X) (_ : ∀ j, AnalyticBorelGraph (K j).r)
    (_ : ∀ j x y, E.r x y → (K j).r x y)
    (_ : Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r))
    (D : JointArrowNativeTests.{u,v,f,max x v,p,m,t,q,k,l} B E K univ)
    {O : Type r} [Countable O] {Values : O → Type b}
    [∀ i, MeasurableSpace (Values i)] [∀ i, StandardBorelSpace (Values i)]
    (read : ∀ i, PairApart E → Values i) (_ : ∀ i, Measurable (read i))
    (_ : ∀ i (p q : PairApart E), E.r p.val.1 q.val.1 → E.r p.val.2 q.val.2 → read i p = read i q),
    ∃ (center : X) (g : Y → X), Measurable g ∧
      ∃ red : ∀ a b, F.r a b ↔ E.r (g a) (g b),
        Original1873FourAnswersOn.{u,v,f,y,max x v,p,m,t,q,k,k₀,l} B E K D center g ∧
        ∀ i (p q : PairApart F), read i (hostPairMap E F g red p) =
          read i (hostPairMap E F g red q)

/-- Both actual original directions. The reverse uses independently
the no-task ordered-color test and the ordinary label-only test on
the genuine zero-residual kernel bank. -/
theorem original1873_common_answers_homogeneous_pairs_iff
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0 < a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]
    {J : Type v} [Countable J] {I : Type w} {Tgt : I → Type s}
    [∀ i, MeasurableSpace (Tgt i)] [∀ i, Nonempty (Tgt i)]
    (S T : I → Set J) (Q : ∀ i, Chapter1.Relation (Tgt i)) (hQ : ∀ i y, Q i y y)
    (E : Setoid X) (F : Setoid Y)
    (mF : MeasurableSet {p : Y × Y | F.r p.1 p.2}) (hClasses : ∃ x y, ¬ F.r x y)
    (below : Chapter1.Reduces F.r
      (FS (instantiatedPrintedIntervalTheorem 1
        (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))).L 1).rel)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel E.r ∧
      Chapter1.Reduces E.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel) :
    Original1873EverySystemHasOneOrderedCopy.{u,v,w,f,y,x,p,m,t,q,k,k₀,l,r,s,b}
      (instantiatedPrintedIntervalTheorem 1
        (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))) S T Q E F ↔
      PrintedFirstJumpLiteralPosetPinned F ∧
        ∀ j, CutAdmissible (a := a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
          Chapter1.cut j univ < a := by
  let M := instantiatedPrintedIntervalTheorem a hc
  let B := instantiatedPrintedIntervalTheorem 1 (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))
  let := upgradeStandardBorel X
  constructor
  · intro all
    constructor
    · refine original1873_canonical_host_ordered_copies_force_pinning M.L a E F hE.2 mF ?_
      intro O _ V _ _ read mRead inv
      let K (_ : J) := original1873_universalKernel X
      have mK (j : J) : AnalyticBorelGraph (K j).r := MeasurableSet.univ.analyticSet
      let D := JointArrowNativeTests.empty B E K (univ : Set J)
      obtain ⟨_,g,mg,red,_,flat⟩ :=
        all K mK (fun _ _ _ _ => trivial) (original1873_universalKernel_rules S T Q hQ)
          D read mRead inv
      exact ⟨g,mg,red,flat⟩
    · intro j hj
      have hle := Chapter1.cut_le_height hj.1 (univ : Set J)
      by_contra h
      have whole : Chapter1.cut j univ = a := le_antisymm hle (le_of_not_gt h)
      obtain ⟨K,A,mK,cK,rule,localA,oneClass⟩ :=
        original1873_whole_cut_singleton_labels hc ha M S T Q hQ E hE.2 j hj whole
          (endMenuLiftedFS.{u,f} B.L 1).r
      let D₀ : JointArrowNativeTests.{u,v,f,max x v,p,m,t,q,k,l} B E K univ :=
        JointArrowNativeTests.empty B E K univ
      let D : JointArrowNativeTests.{u,v,f,max x v,p,m,t,q,k,l} B E K univ :=
        { D₀ with
          Native := ULift.{x} J
          nativeCount := inferInstance
          nativeIndex := fun j => ⟨j.down,mem_univ _⟩
          problem := A
          localTest := localA }
      let V (i : PEmpty.{r+1}) : Type b := i.elim
      let _ : ∀ i : PEmpty.{r+1}, MeasurableSpace (V i) := fun i => i.elim
      let _ : ∀ i : PEmpty.{r+1}, StandardBorelSpace (V i) := fun i => i.elim
      obtain ⟨_,g,_,red,answers,_⟩ :=
        all K (fun j => (mK j).analyticSet) cK rule D (Values := V)
          (fun i : PEmpty.{r+1} => i.elim) (fun i => i.elim) (fun i => i.elim)
      obtain ⟨p,q,hn⟩ := hClasses
      exact hn ((red p q).mpr (oneClass g answers.2.1 p q))
  · rintro ⟨pin,pass⟩ K mK cK rule D O _ V _ _ read mRead inv
    obtain ⟨e,me,eRel⟩ := literalPrintedFS_one_to_injectiveFirstJump B.L
    obtain ⟨b,mb,bRel⟩ := below
    have hBelow : PrintedInjectiveFirstJumpReduction F :=
      ⟨e ∘ b,me.comp mb,fun x y => (bRel x y).trans (eRel (b x) (b y))⟩
    exact original1873_all_four_and_ordered_sufficiency hc ha S T Q hQ E F hE.1
      pass mF hBelow pin K mK cK rule D read mRead inv

#print axioms original1873_common_answers_homogeneous_pairs_iff

end InvariantsUniversality.EndModel
