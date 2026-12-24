import IUEndUniversalPrintedCorollary

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
noncomputable section
universe u v w z f g m

inductive EndNumberScore
  | unit
  | strictHalf
  | positive
  deriving DecidableEq

def EndNumberScore.accepts : EndNumberScore→ℝ≥0∞→Prop
  | .unit => fun r=>r=1
  | .strictHalf => fun r=>1/2<r
  | .positive => fun r=>0<r

structure EndNumberTestFamily {X : Type f} [MeasurableSpace X] {J : Type v}
    {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) where
  K : J→Setoid X
  mK : ∀ i,MeasurableSet {p : X×X | (K i).r p.1 p.2}
  hK : ∀ i x y,E x y→(K i).r x y
  rule : Chapter1.satisfiesKernelRules S T Q (fun i=>(K i).r)
  R : J→X→Set (FairTape×FairTape)
  mR : ∀ i,MeasurableSet {p : X×(FairTape×FairTape) | p.2∈R i p.1}
  same : ∀ i x y,(K i).r x y→R i x=R i y
  oneSup : ∀ i x,(⨆ μ : EndExactFairCouplings,μ.val (R i x))=1

def endNumber_fromAttainingBank {X : Type f} [MeasurableSpace X] {J : Type v}
    {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    {E : Chapter1.Relation X} {S T : I→Set J} {Q : ∀ i,Chapter1.Relation (Y i)}
    (B : EndUniversalTestBank E S T Q) : EndNumberTestFamily E S T Q := by
  refine ⟨B.K,B.mK,B.hK,B.rule,B.R,B.mR,B.same,?_⟩
  intro i x
  apply le_antisymm
  · apply iSup_le
    intro μ
    have un : μ.val Set.univ=1 := by rw [← Measure.fst_univ,μ.property.1,measure_univ]
    exact (measure_mono (subset_univ _)).trans_eq un
  · obtain ⟨μ,hμ,eq⟩ := B.attained i x
    exact eq ▸ le_iSup (fun q : EndExactFairCouplings=>q.val (B.R i x)) ⟨μ,hμ⟩

theorem EndNumberTestFamily.point_accepts
    {X : Type f} [MeasurableSpace X] {J : Type v}
    {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    {E : Chapter1.Relation X} {S T : I→Set J} {Q : ∀ i,Chapter1.Relation (Y i)}
    (B : EndNumberTestFamily E S T Q) (mode : EndNumberScore)
    (attain : mode=.unit → ∀ i x,∃ μ∈EndExactFairCouplings,μ (B.R i x)=1) (i : J) (x : X) :
    ∃ μ∈EndExactFairCouplings,mode.accepts (μ (B.R i x)) := by
  cases mode with
  | unit => exact attain rfl i x
  | strictHalf =>
    have hh : (1/2 : ℝ≥0∞)<⨆ μ : EndExactFairCouplings,μ.val (B.R i x) := by
      rw [B.oneSup]
      norm_num
    obtain ⟨μ,hμ⟩ := lt_iSup_iff.1 hh
    exact ⟨μ.val,μ.property,hμ⟩
  | positive =>
    have hh : 0<⨆ μ : EndExactFairCouplings,μ.val (B.R i x) := by rw [B.oneSup]; exact zero_lt_one
    obtain ⟨μ,hμ⟩ := lt_iSup_iff.1 hh
    exact ⟨μ.val,μ.property,hμ⟩

theorem EndNumberTestFamily.succeeds_on_joint_class
    {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z] {J : Type v}
    {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    {E : Chapter1.Relation X} {S T : I→Set J} {Q : ∀ i,Chapter1.Relation (Y i)}
    (B : EndNumberTestFamily E S T Q) (mode : EndNumberScore)
    (attain : mode=.unit → ∀ i x,∃ μ∈EndExactFairCouplings,μ (B.R i x)=1)
    (F : Chapter1.Relation Z) (U : Set J)
    (h : ∃ x,Chapter1.Reduces F
      (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint (fun i=>(B.K i).r) U) x))) :
    EndUniversalFixedScores F E U B.R mode.accepts := by
  obtain ⟨x,f,mf,rf⟩ := h
  refine ⟨fun z=>(f z).val,measurable_subtype_coe.comp mf,rf,fun i hi=>?_⟩
  obtain ⟨q,hq,eq⟩ := B.point_accepts mode attain i x
  refine ⟨q,hq,fun z=>?_⟩
  rw [B.same i _ _ ((B.K i).symm ((f z).property i hi))]
  exact eq

def EndNumberCover {a : Ordinal.{u}} (L : LadderSystem.{u})
    {J : Type v} {I : Type w} {Y : I→Type z} [∀ i,MeasurableSpace (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) {W : Type m}
    (v : W→J→Ordinal.{u}) : Prop :=
  (∀ i,CutAdmissible (a:=a) L S T Q (v i)) ∧
  ∀ U,∃ i,Chapter1.tail a (Chapter1.cut (v i) U)=ResidualCut a L S T Q U

/-- Each successful collection yields a cover of no larger indexed size.
At a critical degree, success on every family contradicts the definition
of testing; no extraction of an optimum is used in the non-unit modes. -/
theorem endNumber_critical_collection_to_vector_cover
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hFwd : Chapter1.Reduces (FS M.L a).rel E)
    {W : Type m} [Nonempty W] (B : W→EndNumberTestFamily E S T Q) (mode : EndNumberScore)
    (attain : mode=.unit → ∀ k i x,∃ μ∈EndExactFairCouplings,μ ((B k).R i x)=1)
    (fail : ∀ U,ResidualCut a M.L S T Q U<a → ¬∀ k,
      EndUniversalFixedScores (FS M.L (ResidualCut a M.L S T Q U+1)).rel E U (B k).R mode.accepts) :
    ∃ j : W→J→Ordinal.{u},EndNumberCover (a:=a) M.L S T Q j := by
  let := upgradeStandardBorel X
  have local' (k : W) := endUniversal_one_vec_all_lower_fibers hc ha M E S T Q hFwd (fun i=>((B k).K i).r)
    ⟨fun i=>((B k).mK i).analyticSet,fun i=>((B k).K i).iseqv,(B k).hK⟩ (B k).rule
  choose j hj hl using local'
  refine ⟨j,hj,?_⟩
  intro U
  by_contra! hn
  let d := ResidualCut a M.L S T Q U
  have lt (k : W) : d<Chapter1.tail a (Chapter1.cut (j k) U) :=
    lt_of_le_of_ne (Chapter1.minResidual_le (hj k) a U) (Ne.symm (hn k))
  have hda : d<a := (lt (Classical.choice ‹Nonempty W›)).trans_le (Ordinal.sub_le_self _ _)
  apply fail U hda
  intro k
  let l := Chapter1.tail a (Chapter1.cut (j k) U)
  have bl : d+1≤l := by simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt (lt k)
  have b₀ : 0<d+1 := by simpa only [Order.succ_eq_add_one] using zero_le.trans_lt (Order.lt_succ d)
  have la : l≤a := Ordinal.sub_le_self _ _
  have red := (positiveFS_reduces_interval_iff M.L hc (fsStrictBelow_of_countable hc M.L) b₀ (bl.trans la) la).2 bl
  obtain ⟨x,hr⟩ := hl k U
  exact (B k).succeeds_on_joint_class mode (fun hm=>attain hm k) _ U ⟨x,red.trans hr⟩

#print axioms endNumber_fromAttainingBank
#print axioms EndNumberTestFamily.point_accepts
#print axioms EndNumberTestFamily.succeeds_on_joint_class
#print axioms endNumber_critical_collection_to_vector_cover
end
end InvariantsUniversality.Chapter18
