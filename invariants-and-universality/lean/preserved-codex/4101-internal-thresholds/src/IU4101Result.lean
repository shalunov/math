import IU4101Pinned
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- The full printed pair of conclusions for the specified presentation.
The production of the actual raw presentation is a separate prerequisite. -/
def Both (w X B R a Q : V) := Tests Q a ∧ Simultaneous w X B R a

/-- No choice universe or lower-classification theorem is assumed in
this alternative. If the cutoff test fails, one specific circuit works
even in every compatible transitive choice realization of those codes. -/
theorem testsOrCircuit (H : ZF V) {w a L C E Q X B R P p : V}
    (hw : omega w) (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (W : Presentation w X B R a Q P p) (sim : Simultaneous w X B R a)
    {charts : V → V → Prop} (localLifts : LocalLifts charts w X B R a C) :
    Tests Q a ∨
    ∃ b t c Z Y T g A N M, ¬ void b ∧ le b a ∧ Threshold a b t ∧ tail t a c ∧
      c ∈ b ∧ ¬ void c ∧ Every Q a b Z ∧ emb (row Q t) (el Z) ∧
      charts c T ∧ (∀ y, y ∈ Y ↔ row C c y) ∧ Basic w Y T ∧
      Reduction w X B R b C E c T g ∧ Matrix w A ∧ Matrix w N ∧ Matrix w M ∧
      Founded w A ∧ OnCode w B T g A N M ∧
      ∀ d : Pin w a L X B R b C E c T A N M, d.Valid → ¬ d.Bad := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  intro b pb ba
  refine ⟨thresholdExists H ha (leOrd ha ba) pb,?_⟩
  intro t cut Z
  refine ⟨?_,forcedFiber H hw tw lad ha G lo W sim cut⟩
  intro every inc
  obtain ⟨c,tc,cb,pc,Y,T,g,car,base,chart,red⟩ :=
    obstructionAtThreshold H hw tw lad ha G lo W localLifts ba cut every inc
  obtain ⟨A,N,M,ma,mn,mm,wf,on⟩ := red.2.1
  exact no ⟨b,t,c,Z,Y,T,g,A,N,M,pb,ba,cut,tc,cb,pc,every,inc,chart,car,base,
    red,ma,mn,mm,wf,on,fun d v => d.clear H ha lad tw v wf car base red on⟩

theorem strictRows_of_inputs (H : ZF V) {w a L C E Q X B R P p : V}
    (hw : omega w) (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (W : Presentation w X B R a Q P p) {charts : V → V → Prop}
    (lifts : LocalLifts charts w X B R a C)
    (relative : RelativeTests charts w a L X B R C E)
    {b c : V} (ba : le b a) (cb : c ∈ b) :
    emb (row Q c) (row Q b) ∧ ¬ emb (row Q b) (row Q c) := by
  refine ⟨rowMono H tw lad ha hw (inhabitedCodes H hw tw ha G lo) (.inl cb) ba,?_⟩
  intro h
  obtain ⟨pc,code'⟩ := positiveObstruction H hw tw lad ha G lo W lifts ba cb h
  exact excludeReverse H ha lad tw relative ba cb pc code'

/-- First clause conditional only on the named geometric and model
inputs. The index family in sim is arbitrary, not assumed countable. -/
theorem cardinalThresholds_of_inputs (H : ZF V) {w a L C E Q X B R P p : V}
    (hw : omega w) (tw : tower w a L C E Q) (lad : ladder w a L) (ha : ord a)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (W : Presentation w X B R a Q P p) (sim : Simultaneous w X B R a)
    {charts : V → V → Prop} (lifts : LocalLifts charts w X B R a C)
    (relative : RelativeTests charts w a L X B R C E) : Tests Q a := by
  intro b pb ba
  refine ⟨thresholdExists H ha (leOrd ha ba) pb,?_⟩
  intro t cut Z
  refine ⟨?_,forcedFiber H hw tw lad ha G lo W sim cut⟩
  intro every inc
  obtain ⟨d,td,db⟩ := cut.2.1
  exact (strictRows_of_inputs H hw tw lad ha G lo W lifts relative ba db).2
    (reverseFromTest H hw tw ha G lo cut.1 td every inc)

/-- Conditional assembly only. The shared common-kernel producer
is a required argument, including the full second clause. -/
theorem conditional_4_10_1 (H : ZF V) {w a L C E Q X B R P p : V}
    (hw : omega w) (ad : AD w) (ha : ord a) (pa : ¬ void a)
    (countable : emb (el a) (el w)) (lad : ladder w a L) (tw : tower w a L C E Q)
    (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (W : Presentation w X B R a Q P p)
    (shared : AD w → ¬ void a → emb (el a) (el w) → Simultaneous w X B R a)
    {charts : V → V → Prop} (selectRange : AD w → LocalLifts charts w X B R a C)
    (relative : RelativeTests charts w a L X B R C E) : Both w X B R a Q := by
  have sim := shared ad pa countable
  exact ⟨cardinalThresholds_of_inputs H hw tw lad ha G lo W sim (selectRange ad) relative,sim⟩
end IU4101
