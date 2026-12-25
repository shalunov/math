import IUEndModel1873OriginalHomogeneousFixedAnswersBiconditional

open Set Function MeasureTheory ProbabilityTheory Ordinal Order
open scoped Classical ENNReal Topology

namespace InvariantsUniversality.EndModel
open Chapter4.Interval Chapter4.FiberTests Chapter18
open Transport.JointOptimalLaws Transport.SimultaneousImprovement
open HomogeneousHost GregoryFragment GregoryPairs

universe u v w f y x p m t q k k₀ r s b

section Data
variable (M : InstantiatedPrintedIntervalTheorem (1 : Ordinal.{u}))
variable {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
variable (E : Setoid X) {J : Type v} (K : J → Setoid X)

/-- §18.1 data with the three physical experiments of §7.3.1.
Only the printed hypotheses on the experiments are supplied here.
The public conversion provides the controlled local solvers. -/
structure Printed1873Tests where
  Native : Type x
  nativeCount : Countable Native
  nativeIndex : Native→(Set.univ : Set J)
  problem : Chapter1.Common.Problem.{x,f,f,p}
    (fun _ : Native=>X) (fun i=>(K (nativeIndex i)).r) (fun _=>id)
  localTest : problem.Local E.r (endMenuLiftedFS.{u,f} M.L 1).r
  Law : Type m
  lawCount : Countable Law
  lawIndex : Law→(Set.univ : Set J)
  experiment : Law→PrintedUniformExperiment.{f} X E
  control : ∀ j y,∃ μ : Measure (experiment j).toLocal.Space,IsFiniteMeasure μ ∧
    ∀ x,(K (lawIndex j)).r x y→
      let R := JointSection (experiment j).toLocal.S x
      let C := {q : (experiment j).toLocal.Q // q.val.restrict R≪μ}
      Nonempty C ∧ (⨆ q : (experiment j).toLocal.Q,q.val R)=(⨆ q : C,q.val.val R)
  Compact : Type t
  compactCount : Countable Compact
  compactIndex : Compact→(Set.univ : Set J)
  quota : let := upgradeStandardBorel X
    ∀ i : Compact,EndExactCompactField.{f,p,q} E (K (compactIndex i))
  Marks : Type k
  marksCount : Countable Marks
  markIndex : Marks→(Set.univ : Set J)
  event : Marks→X→Set FairTape
  mEvent : ∀ i,MeasurableSet {p : X×FairTape | p.2∈event i p.1}
  markClass : ∀ i x y,(K (markIndex i)).r x y→event i x=event i y

def Printed1873Tests.empty : Printed1873Tests.{u,v,f,x,p,m,t,q,k} M E K where
  Native := PEmpty
  nativeCount := inferInstance
  nativeIndex i := i.elim
  problem := {
    Answer := fun _=>PUnit
    carrier := fun i=>i.elim
    ms := fun i=>i.elim
    std := fun i=>i.elim
    good := fun i=>i.elim
    nonempty := fun i=>i.elim
    eligible := fun i=>i.elim }
  localTest i := i.elim
  Law := PEmpty
  lawCount := inferInstance
  lawIndex i := i.elim
  experiment i := i.elim
  control i := i.elim
  Compact := PEmpty
  compactCount := inferInstance
  compactIndex i := i.elim
  quota i := i.elim
  Marks := PEmpty
  marksCount := inferInstance
  markIndex i := i.elim
  event i := i.elim
  mEvent i := i.elim
  markClass i := i.elim

variable {M E K}

/-- Specialization to the public bundle, retaining the very same laws,
observation classes, quotas, and events. -/
noncomputable def Printed1873Tests.native
    (D : Printed1873Tests.{u,v,f,x,p,m,t,q,k} M E K) :
    JointArrowNativeTests.{u,v,f,x,p,m,t,q,k,0} M E K univ where
  Native := D.Native
  nativeCount := D.nativeCount
  nativeIndex := D.nativeIndex
  problem := D.problem
  localTest := D.localTest
  Law := D.Law
  lawCount := D.lawCount
  lawIndex := D.lawIndex
  experiment i := (D.experiment i).toLocal
  control := D.control
  Compact := D.Compact
  compactCount := D.compactCount
  compactIndex := D.compactIndex
  quota := D.quota
  Marks := D.Marks
  markIndex := D.markIndex
  event := D.event
  mEvent := D.mEvent
  markClass := D.markClass

end Data

def EveryPrinted1873SystemHasOneOrderedCopy
    (B : InstantiatedPrintedIntervalTheorem (1 : Ordinal.{u}))
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type y} [MeasurableSpace Y] {J : Type v}
    {I : Type w} {Tgt : I → Type s} [∀ i, MeasurableSpace (Tgt i)]
    (S T : I → Set J) (Q : ∀ i, Chapter1.Relation (Tgt i))
    (E : Setoid X) (F : Setoid Y) : Prop :=
  ∀ (K : J → Setoid X) (_ : ∀ j, AnalyticBorelGraph (K j).r)
    (_ : ∀ j x y, E.r x y → (K j).r x y)
    (_ : Chapter1.satisfiesKernelRules S T Q (fun j => (K j).r))
    (D : Printed1873Tests.{u,v,f,max x v,p,m,t,q,k} B E K)
    {O : Type r} [Countable O] {Values : O → Type b}
    [∀ i, MeasurableSpace (Values i)] [∀ i, StandardBorelSpace (Values i)]
    (read : ∀ i, PairApart E → Values i) (_ : ∀ i, Measurable (read i))
    (_ : ∀ i (p q : PairApart E), E.r p.val.1 q.val.1 → E.r p.val.2 q.val.2 → read i p = read i q),
    ∃ (center : X) (g : Y → X), Measurable g ∧
      ∃ red : ∀ a b, F.r a b ↔ E.r (g a) (g b),
        Original1873FourAnswersOn.{u,v,f,y,max x v,p,m,t,q,k,k₀,0} B E K D.native center g ∧
        ∀ i (p q : PairApart F), read i (hostPairMap E F g red p) =
          read i (hostPairMap E F g red q)

/-- Both actual original directions. The reverse uses independently
the no-task ordered-color test and the ordinary label-only test on
the genuine zero-residual kernel bank. -/
theorem printed1873_common_answers_homogeneous_pairs_iff
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0 < a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]
    {J : Type v} [Countable J] [Nonempty J] {I : Type w} {Tgt : I → Type s}
    [∀ i, MeasurableSpace (Tgt i)] [∀ i, StandardBorelSpace (Tgt i)] [∀ i, Nonempty (Tgt i)]
    (S T : I → Set J) (H : ∀ i, Setoid (Tgt i))
    (_analytic : ∀ i, AnalyticBorelGraph (H i).r)
    (E : Setoid X) (F : Setoid Y)
    (hClasses : ∃ x y, ¬ F.r x y)
    (below : Chapter1.Reduces F.r
      (FS (instantiatedPrintedIntervalTheorem 1
        (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))).L 1).rel)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel E.r ∧
      Chapter1.Reduces E.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel) :
    EveryPrinted1873SystemHasOneOrderedCopy.{u,v,w,f,y,x,p,m,t,q,k,k₀,r,s,b}
      (instantiatedPrintedIntervalTheorem 1
        (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))) S T (fun i => (H i).r) E F ↔
      PrintedFirstJumpLiteralPosetPinned F ∧
        ∀ j, CutAdmissible (a := a) (instantiatedPrintedIntervalTheorem a hc).L S T (fun i => (H i).r) j →
          Chapter1.cut j univ < a := by
  let Q (i : I) := (H i).r
  have hQ (i : I) (y : Tgt i) : Q i y y := (H i).refl y
  let M := instantiatedPrintedIntervalTheorem a hc
  let B := instantiatedPrintedIntervalTheorem 1 (countableOrdinalDown hc (Order.one_le_iff_pos.mpr ha))
  have mF : MeasurableSet {p : Y × Y | F.r p.1 p.2} := by
    obtain ⟨e,me,red⟩ := below
    have m := (fsBorel B.L 1).preimage ((me.comp measurable_fst).prodMk (me.comp measurable_snd))
    exact m.congr (Set.ext fun p => (red p.1 p.2).symm)
  let := upgradeStandardBorel X
  constructor
  · intro all
    constructor
    · refine original1873_canonical_host_ordered_copies_force_pinning M.L a E F hE.2 mF ?_
      intro O _ V _ _ read mRead inv
      let K (_ : J) := original1873_universalKernel X
      have mK (j : J) : AnalyticBorelGraph (K j).r := MeasurableSet.univ.analyticSet
      let D := Printed1873Tests.empty B E K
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
      let D₀ : Printed1873Tests.{u,v,f,max x v,p,m,t,q,k} B E K :=
        Printed1873Tests.empty B E K
      let D : Printed1873Tests.{u,v,f,max x v,p,m,t,q,k} B E K :=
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
    exact (original1873_common_answers_homogeneous_pairs_iff.{u,v,w,f,y,x,p,m,t,q,k,k₀,0,r,s,b}
      hc ha S T Q hQ E F mF hClasses below hE).mpr ⟨pin,pass⟩ K mK cK rule
      D.native read mRead inv

#print axioms Printed1873Tests.native
#print axioms printed1873_common_answers_homogeneous_pairs_iff
end InvariantsUniversality.EndModel
