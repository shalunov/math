import IUEndExactControlledHaar

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.Interval.BankSharpness
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
noncomputable section
universe u v w z f

def endUniversal_prefixKernel {a : Ordinal.{u}} (L : LadderSystem.{u})
    {X : Type f} (p : X→(FS L a).carrier) (j : Ordinal.{u}) : Setoid X :=
  ⟨fun x y=>BankPrefix L a j (p x) (p y),(bankPrefixEquiv L a j).comap p⟩

theorem endUniversal_prefixKernel_borel {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {X : Type f} [MeasurableSpace X]
    (p : X→(FS L a).carrier) (mp : Measurable p) (j : Ordinal.{u}) :
    MeasurableSet {q : X×X | (endUniversal_prefixKernel L p j).r q.1 q.2} :=
  ((mp.comp measurable_fst).prodMk (mp.comp measurable_snd)) (bankPrefixBorel L a j hc)

theorem endUniversal_prefixKernel_upper {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {X : Type f} [MeasurableSpace X]
    (p : X→(FS L a).carrier) (mp : Measurable p) (j : Ordinal.{u}) (hj : j≤a) :
    Chapter1.Reduces (endUniversal_prefixKernel L p j).r (IntervalCode L j).rel := by
  let X₀ := BankClass L a 0 (FS L a).point
  let e (x : X) : X₀ := ⟨p x,fun r h=>(not_lt_zero h).elim⟩
  have h := (bankClassUpper L hc 0 j hj (FS L a).point).comp e mp.subtype_mk
  change Reads (fun x y=>BankPrefix L a j (p x) (p y)) (IntervalCode L j)
  simpa only [Ordinal.sub_zero] using h

/-- The explicit prefix family uses a single concrete reduction p.
This keeps the literal prefixes available for the quantitative tests. -/
theorem endUniversal_prefixKernel_rules {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (ha : 0<a)
    {X : Type f} [MeasurableSpace X] {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] (E : Chapter1.Relation X)
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (p : X→(FS L a).carrier) (mp : Measurable p)
    (rel : ∀ x y,E x y↔(FS L a).rel (p x) (p y))
    (j : J→Ordinal.{u}) (hj : CutAdmissible (a:=a) L S T Q j) :
    let K := fun i=>(endUniversal_prefixKernel L p (j i)).r
    (∀ i x y,E x y→K i x y) ∧ Chapter1.satisfiesKernelRules S T Q K ∧
      ∀ U x,Chapter1.Reduces (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x))
        (IntervalCode L (Chapter1.tail a (Chapter1.cut j U))).rel := by
  let K := fun i=>(endUniversal_prefixKernel L p (j i)).r
  have compare (U : Set J) (x y : X) :
      Chapter1.joint K U x y↔BankPrefix L a (Chapter1.cut j U) (p x) (p y) := by
    change Chapter1.joint (fun i=>BankPrefix L a (j i)) U (p x) (p y) ↔ _
    rw [Chapter1.prefix_joint (bankPrefixChain L a) hj.1 U]
  have ee (x y : X) : E x y↔BankPrefix L a a (p x) (p y) := (rel x y).trans (bankPrefix_top ha _ _).symm
  refine ⟨fun i x y h=>(bankPrefixChain L a).decreasing (hj.1 i) le_rfl ((ee x y).1 h),?_,?_⟩
  · intro k x
    exact (pullbackRestriction p mp (compare (S k)) (compare (T k)) x).trans
      ((bankChapter1ClassUpper L hc _ _ (Chapter1.cut_le_height hj.1 (T k)) (p x)).trans
        (hj.2 k))
  · intro U x
    exact (pullbackRestriction p mp (compare U) ee x).trans
      (bankChapter1ClassUpper L hc _ _ le_rfl (p x))

/-- On the actual all-rank canonized source, none of the new cuts exceeds
its known original prefix bound. This is genuine ordinal strictness,
including the trivial rank-zero guard. -/
theorem endUniversal_rawCopy_prefixBounds
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] (E : Chapter1.Relation X)
    (hfwd : Chapter1.Reduces (FS M.L a).rel E)
    (p : X→(FS M.L a).carrier) (mp : Measurable p)
    (rel : ∀ x y,E x y↔(FS M.L a).rel (p x) (p y))
    (j : J→Ordinal.{u}) (hj : ∀ i,j i≤a) :
    ∃ (g : ActualDiagram M→X) (l : J→Ordinal.{u}),Measurable g ∧ (∀ i,l i≤j i) ∧
      (∀ x y,ActualPrefix M a x y↔E (g x) (g y)) ∧
      (∀ i x y,(endUniversal_prefixKernel M.L p (j i)).r (g x) (g y)↔ActualPrefix M (l i) x y) := by
  let := upgradeStandardBorel X
  let _ : Countable (Rank a) := hc
  let D := printedDiagramSpec M.schedule
  let _ : PolishSpace (ActualDiagram M) := diagramPolish D
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  let L := M.L
  let R (i : J) := endUniversal_prefixKernel L p (j i)
  have hk : Chapter1.AnalyticCoarsenings E (fun i=>(R i).r) := by
    refine ⟨fun i=>(endUniversal_prefixKernel_borel L hc p mp (j i)).analyticSet,fun i=>(R i).iseqv,?_⟩
    intro i x y h
    exact (bankPrefixChain L a).decreasing (hj i) le_rfl ((bankPrefix_top ha _ _).2 ((rel x y).1 h))
  obtain ⟨r,mr,hr⟩ := (actual_prefix_to_fs ha M).trans hfwd
  have hP := Chapter1.pull_analytic_coarsenings hk mr hr
  obtain ⟨g,l,mg,hl,hg,hK⟩ := actual_analytic_canonization_of_411 hc ha M _ hP
  let f := r∘g
  have mf := mr.comp mg
  have fe (x y) : ActualPrefix M a x y↔E (f x) (f y) := (hg x y).trans (hr _ _)
  have fk (i : J) (x y) : (R i).r (f x) (f y)↔ActualPrefix M (l i) x y := hK i x y
  refine ⟨f,l,mf,?_,fe,fk⟩
  intro i
  by_cases h0 : l i=0
  · simp [h0]
  have pos := pos_iff_ne_zero.2 h0
  have red : Chapter1.Reduces (ActualPrefix M (l i)) (R i).r := ⟨f,mf,fun x y=>(fk i x y).symm⟩
  have start : Chapter1.Reduces (FS L (l i)).rel (ActualPrefix M (l i)) := (M.initial (l i) pos (hl i)).1
  exact (positiveFS_reduces_interval_iff L hc (fsStrictBelow_of_countable hc L) pos (hl i) (hj i)).mp
    ((start.trans red).trans (endUniversal_prefixKernel_upper L hc p mp (j i) (hj i)))

#print axioms endUniversal_prefixKernel_rules
#print axioms endUniversal_rawCopy_prefixBounds
end
end InvariantsUniversality.Chapter18
