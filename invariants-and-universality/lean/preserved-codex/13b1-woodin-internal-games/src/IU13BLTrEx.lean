import IU13BLTrBoolean

/-! The existential rule quantifies over the actual transported tuple
domain, including tuples that are not pointwise images. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {X N j R n W U i A B : M.obj}

def GraphEx (M : ZFCModel.{0}) (R n U i A B : M.obj) :=
  ∀ p s, M.atPair R p p → M.mem s U →
    (M.atPair B p s ↔ ∃ t, M.mem t U ∧ GraphOff M n i s t ∧ M.atPair A p t)

theorem graph_ex (v : Tuples M n W U) :
    GraphEx M R n U i A B ↔ ExTable M R n U i A B := by
  unfold GraphEx ExTable
  apply forall_congr'
  intro p
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  apply forall_congr'
  intro hs
  apply iff_congr Iff.rfl
  apply exists_congr
  intro t
  exact and_congr_right fun ht => and_congr (graph_off (v.1 _ hs) (v.1 _ ht)) Iff.rfl

theorem Bounded.exTable (M : ZFCModel.{0}) :
    Bounded M (fun v => GraphEx M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  unfold GraphEx
  apply Bounded.table
  apply Bounded.iff
  · apply Bounded.edge
  apply Bounded.some
  apply Bounded.both
  · apply Bounded.off
  apply Bounded.edge

theorem transfer_ex (e : Elementary M X N j) (tx : M.isTrans X) (tn : M.isTrans N)
    (mr : M.mem R X) (mn : M.mem n X) (mw : M.mem W X) (mu : M.mem U X)
    (mi : M.mem i X) (ma : M.mem A X) (mb : M.mem B X)
    (v : Tuples M n W U) (h : ExTable M R n U i A B) :
    ExTable M (M.app j R) (M.app j n) (M.app j U) (M.app j i) (M.app j A) (M.app j B) :=
  (graph_ex (transfer_tuples e tx tn mn mw mu v)).mp
    (((Bounded.exTable M).transfer6 e tx tn mr mn mu mi ma mb).mp ((graph_ex v).mpr h))

end IU13B1.Large.Lift
