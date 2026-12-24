import IUEndNumberCritical
import IUEndUniversalPositivePrefixUpper

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v w z f g m

/-- Positive scores on the explicit prefix test enforce the actual
remaining degree on positive-rank jumps, even when the range meets
many visible prefixes. This includes the smooth terminal case. -/
theorem endNumber_explicitHaar_positive_jump_upper
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a) (hb : b≤a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (p : X→(FS M.L a).carrier) (mp : Measurable p) (ep : ∀ x y,E x y↔(FS M.L a).rel (p x) (p y))
    (j : J→Ordinal.{u}) (hj : CutAdmissible (a:=a) M.L S T Q j)
    (e : X→FairTape) (he : MeasurableEmbedding e) (U : Set J)
    (score : EndUniversalFixedScores (FS M.L b).rel E U
      (endUniversal_explicitHaarBank hc ha M E S T Q p mp ep j hj e he).R (fun r=>0<r)) :
    b≤Chapter1.tail a (Chapter1.cut j U) := by
  let B := endUniversal_explicitHaarBank hc ha M E S T Q p mp ep j hj e he
  let Z := (FS M.L b).carrier
  let _ : Nonempty Z := ⟨(FS M.L b).point⟩
  obtain ⟨r,mr,rr,sc⟩ := score
  have laws (i : U) := sc i.val i.property
  choose q hq qpos using laws
  have fin (i : U) : IsFiniteMeasure (q i) := by
    have eq : q i Set.univ=1 := by rw [← Measure.fst_univ,(hq i).1,measure_univ]
    exact ⟨eq ▸ ENNReal.one_lt_top⟩
  let A (i : J) (z : Z) := B.R i (r z)
  have mA (i : J) (z : Z) : MeasurableSet (A i z) :=
    endMenuHaarEvent_measurable (B.K i) e he (B.mK i) (r z)
  have dA (i : J) (x y : Z) (n : ¬BankPrefix M.L a (j i) ((p∘r) x) ((p∘r) y)) :
      Disjoint (A i x) (A i y) := endMenuHaarEvent_disjoint (B.K i) e he.injective n
  obtain ⟨g,mg,ge⟩ := endUniversal_positive_cut_upper hc ha M.L (p∘r) (mp.comp mr) U j hj.1 A mA dA q fin qpos
  have reduction : Chapter1.Reduces (FS M.L b).rel (FS M.L (Chapter1.tail a (Chapter1.cut j U))).rel :=
    ⟨g,mg,fun x y=>((rr x y).trans (ep _ _)).trans (ge x y)⟩
  by_contra! h
  exact InvariantsUniversality.Chapter4.VirtualBaire.fs_strict_of_lt M.L (countableOrdinalDown hc hb) h reduction

def EndNumberAllTargetTests {a : Ordinal.{u}} (L : LadderSystem.{u})
    {X : Type f} [MeasurableSpace X] {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] {E : Chapter1.Relation X}
    {S T : I→Set J} {Q : ∀ i,Chapter1.Relation (Y i)}
    {W : Type m} (B : W→EndNumberTestFamily E S T Q) (mode : EndNumberScore) : Prop :=
  ∀ (U : Set J) (Z : Type g) [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (F : Setoid Z),MeasurableSet {p : Z×Z | F.r p.1 p.2} →
      (Chapter1.Reduces F.r (IntervalCode L (ResidualCut a L S T Q U)).rel ↔
      ∀ k,EndUniversalFixedScores F.r E U (B k).R mode.accepts)

def EndNumberJumpTests {a : Ordinal.{u}} (L : LadderSystem.{u})
    {X : Type f} [MeasurableSpace X] {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] {E : Chapter1.Relation X}
    {S T : I→Set J} {Q : ∀ i,Chapter1.Relation (Y i)}
    {W : Type m} (B : W→EndNumberTestFamily E S T Q) (mode : EndNumberScore) : Prop :=
  ∀ (U : Set J) (b : Ordinal.{u}),0<b → b≤a →
    (Chapter1.Reduces (FS L b).rel (IntervalCode L (ResidualCut a L S T Q U)).rel ↔
    ∀ k,EndUniversalFixedScores (FS L b).rel E U (B k).R mode.accepts)

/-- Exact physical scope of the three printed ways to test a cover.
The nonexact modes require only pointwise supremum 1. -/
def EndNumberTests {a : Ordinal.{u}} (L : LadderSystem.{u})
    {X : Type f} [MeasurableSpace X] {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] {E : Chapter1.Relation X}
    {S T : I→Set J} {Q : ∀ i,Chapter1.Relation (Y i)}
    {W : Type m} (B : W→EndNumberTestFamily E S T Q) (mode : EndNumberScore) : Prop :=
  (mode=.unit→∀ k i x,∃ μ∈EndExactFairCouplings,μ ((B k).R i x)=1) ∧
  (mode≠.positive→EndNumberAllTargetTests.{u,v,w,z,f,g,m} (a:=a) L B mode) ∧
  (mode=.positive→EndNumberJumpTests (a:=a) L B mode)

theorem endNumber_tests_critical_failure
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] {J : Type v} {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)] {E : Chapter1.Relation X}
    {S T : I→Set J} {Q : ∀ i,Chapter1.Relation (Y i)} (hQ : ∀ i y,Q i y y)
    {W : Type m} (B : W→EndNumberTestFamily E S T Q) (mode : EndNumberScore)
    (tests : EndNumberTests.{u,v,w,z,f,g,m} (a:=a) M.L B mode) :
    ∀ U,ResidualCut a M.L S T Q U<a → ¬∀ k,
      EndUniversalFixedScores (FS M.L (ResidualCut a M.L S T Q U+1)).rel E U (B k).R mode.accepts := by
  intro U hu yes
  let d := ResidualCut a M.L S T Q U
  let b := d+1
  have hb : b≤a := by simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt hu
  have b₀ : 0<b := by simpa only [b,Order.succ_eq_add_one] using zero_le.trans_lt (Order.lt_succ d)
  have impossible (red : Chapter1.Reduces (FS M.L b).rel (IntervalCode M.L d).rel) : False := by
    have le := (positiveFS_reduces_interval_iff M.L hc (fsStrictBelow_of_countable hc M.L) b₀ hb
      (residualCut_le_height M.L S T Q hQ U)).1 red
    exact (not_le_of_gt (by simpa only [b,Order.succ_eq_add_one] using Order.lt_succ d)) le
  by_cases pos : mode=.positive
  · exact impossible ((tests.2.2 pos U b b₀ hb).2 yes)
  · let V := (FS M.L b).carrier
    let Z := ULift.{g} V
    let _ : StandardBorelSpace V := fsStandard M.L b
    let := upgradeStandardBorel V
    let _ : PolishSpace Z := (Homeomorph.ulift : Z ≃ₜ V).isClosedEmbedding.polishSpace
    let _ : BorelSpace Z := inferInstanceAs (BorelSpace (ULift.{g} V))
    let _ : Nonempty Z := ⟨ULift.up (FS M.L b).point⟩
    let F : Setoid Z := ⟨fun x y=>(FS M.L b).rel x.down y.down,⟨fun _=>(FS M.L b).equiv.refl _,
      fun h=>(FS M.L b).equiv.symm h,fun h k=>(FS M.L b).equiv.trans h k⟩⟩
    have mF : MeasurableSet {p : Z×Z | F.r p.1 p.2} :=
      ((measurable_down.comp measurable_fst).prodMk (measurable_down.comp measurable_snd)) (fsBorel M.L b)
    have p (k : W) : EndUniversalFixedScores F.r E U (B k).R mode.accepts := by
      obtain ⟨r,mr,rr,score⟩ := yes k
      exact ⟨r∘ULift.down,mr.comp measurable_down,fun x y=>rr x.down y.down,fun i hi=>by
        obtain ⟨q,hq,hh⟩ := score i hi
        exact ⟨q,hq,fun x=>hh x.down⟩⟩
    obtain ⟨r,mr,rr⟩ := (tests.2.1 pos U Z F mF).2 p
    exact impossible ⟨r∘ULift.up,mr.comp measurable_up,fun x y=>rr (ULift.up x) (ULift.up y)⟩

/-- The exact physical testing family has the same feasible indexed
sizes as the ordinal cover, independently for each of the three modes. -/
theorem endNumber_indexed_sizes_iff
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hQ : ∀ i y,Q i y y)
    (hE : Chapter1.Reduces (FS M.L a).rel E ∧ Chapter1.Reduces E (FS M.L a).rel)
    (W : Type m) [Nonempty W] (mode : EndNumberScore) :
    (∃ j : W→J→Ordinal.{u},EndNumberCover (a:=a) M.L S T Q j) ↔
    ∃ B : W→EndNumberTestFamily E S T Q,EndNumberTests.{u,v,w,z,f,g,m} (a:=a) M.L B mode := by
  constructor
  · rintro ⟨j,hj,hit⟩
    let := upgradeStandardBorel X
    obtain ⟨p,mp,ep⟩ := hE.2
    obtain ⟨e,he⟩ := endMenuHaar_ambient_code X
    let B (k : W) := endUniversal_explicitHaarBank hc ha M E S T Q p mp ep (j k) (hj k) e he
    let C (k : W) := endNumber_fromAttainingBank (B k)
    have fibers (U : Set J) (k : W) : ∃ x,
        Chapter1.Reduces (IntervalCode M.L (ResidualCut a M.L S T Q U)).rel
          (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint (fun i=>((B k).K i).r) U) x)) := by
      have hKa : Chapter1.AnalyticCoarsenings E (fun i=>((B k).K i).r) :=
        ⟨fun i=>((B k).mK i).analyticSet,fun i=>((B k).K i).iseqv,(B k).hK⟩
      exact actual_conditional_lower_of_canonization hc ha M E S T Q
        (actual_analytic_canonization_of_411 hc ha M) hE.1 U _ hKa (B k).rule
    refine ⟨C,fun _ k=>(B k).attained,?_,?_⟩
    · intro notPos U Z _ _ _ F _
      refine ⟨fun h k=>?_,?_⟩
      · obtain ⟨x,r⟩ := fibers U k
        exact (C k).succeeds_on_joint_class mode (fun _=>(B k).attained) F.r U ⟨x,h.trans r⟩
      · intro hs
        obtain ⟨k,hk⟩ := hit U
        have half : EndUniversalFixedScores F.r E U (B k).R (fun r=>1/2<r) := by
          cases mode with
          | unit => exact endUniversal_unit_implies_half F.r E U (B k).R (hs k)
          | strictHalf => exact hs k
          | positive => exact (notPos rfl).elim
        obtain ⟨x,r⟩ := endUniversal_joint_class_of_half F.r E U (B k).K (B k).R
          (fun i=>endMenuHaarEvent_measurable ((B k).K i) e he ((B k).mK i))
          (fun i _ _ h=>endMenuHaarEvent_disjoint ((B k).K i) e he.injective h) half
        have kr := endUniversal_prefixKernel_rules M.L hc ha E S T Q p mp ep (j k) (hj k)
        rw [← hk]
        exact r.trans (kr.2.2 U x)
    · intro pos U b b₀ hb
      refine ⟨fun h k=>?_,?_⟩
      · obtain ⟨x,r⟩ := fibers U k
        exact (C k).succeeds_on_joint_class mode (fun _=>(B k).attained) (FS M.L b).rel U ⟨x,h.trans r⟩
      · intro hs
        obtain ⟨k,hk⟩ := hit U
        have sc : EndUniversalFixedScores (FS M.L b).rel E U (B k).R (fun r=>0<r) := by
          rw [pos] at hs
          exact hs k
        have le := endNumber_explicitHaar_positive_jump_upper hc ha hb M E S T Q p mp ep (j k) (hj k) e he U sc
        rw [hk] at le
        exact (positiveFS_reduces_interval_iff M.L hc (fsStrictBelow_of_countable hc M.L) b₀ hb
          (residualCut_le_height M.L S T Q hQ U)).2 le
  · rintro ⟨B,tests⟩
    exact endNumber_critical_collection_to_vector_cover hc ha M E S T Q hE.1 B mode tests.1
      (endNumber_tests_critical_failure hc M hQ B mode tests)

#print axioms endNumber_explicitHaar_positive_jump_upper
#print axioms endNumber_tests_critical_failure
#print axioms endNumber_indexed_sizes_iff
end
end InvariantsUniversality.Chapter18
