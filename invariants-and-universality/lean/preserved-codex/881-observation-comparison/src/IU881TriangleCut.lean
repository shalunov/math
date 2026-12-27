import IU881FlipAgreement
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

theorem separation_side (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (v : M.sub Y (CutOne M)) : M.sub Y (CutAdd M (separationCut M X Y) X) := by
  rcases cut_comparable a b with h|h
  · rw [separation_formula a b v h]; exact subId _
  rw [cutAdd_comm (separation_cut X Y) a]
  exact subChain h (cut_add_increasing a (separation_cut X Y))

theorem separation_triangle_le (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (c : M.mem Z (NumberCuts M)) (u : M.sub X (CutOne M)) (v : M.sub Y (CutOne M))
    (w : M.sub Z (CutOne M)) (e : M.sub X Y) :
    M.sub (separationCut M X Y) (CutAdd M (separationCut M Z X) (separationCut M Z Y)) := by
  have p := separation_cut Z X
  have q := separation_cut Z Y
  have r := separation_bound a b u v
  rcases cut_comparable (cutAdd_mem p q) (cutOne_mem M) with h|h
  · apply bounded_cut_cancel _ _ _ (separation_cut X Y) (cutAdd_mem p q) a r h u
    rw [separation_formula a b v e,cutAdd_comm p q,cut_add_assoc q p a,separation_symm c a]
    exact subChain (separation_side c b v)
      (cut_add_mono q c q (cutAdd_mem (separation_cut X Z) a) (subId _) (separation_side a c w))
  exact subChain r h

theorem separation_triangle (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (c : M.mem Z (NumberCuts M)) (u : M.sub X (CutOne M)) (v : M.sub Y (CutOne M))
    (w : M.sub Z (CutOne M)) :
    M.sub (separationCut M X Y) (CutAdd M (separationCut M Z X) (separationCut M Z Y)) := by
  rcases cut_comparable a b with h|h
  · exact separation_triangle_le a b c u v w h
  rw [separation_symm a b,cutAdd_comm (separation_cut Z X) (separation_cut Z Y)]
  exact separation_triangle_le b a c v u w h

def twiceCut (M : Model.{u}) (X : M.obj) := CutAdd M X X

theorem square_sum_bound (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (u : M.sub X (CutOne M)) (v : M.sub Y (CutOne M)) :
    M.sub (squareCut M (CutAdd M X Y)) (twiceCut M (CutAdd M (squareCut M X) (squareCut M Y))) := by
  have h := cutMul_mem a b
  have p := square_mem a
  have q := square_mem b
  have s := cut_add_increasing (cutAdd_mem h h) (square_mem (separation_cut X Y))
  rw [cutAdd_comm (cutAdd_mem h h) (square_mem (separation_cut X Y))] at s
  change M.sub _ (CutAdd M (squareChange M X Y) _) at s
  rw [square_expansion a b u v] at s
  unfold squareCut twiceCut
  rw [mulSum a b (cutAdd_mem a b),cut_left_distrib a a b,cut_left_distrib b a b,cutMul_comm b a,
    cutAdd_comm h (cutMul_mem b b),cut_add_rotate_four (cutMul_mem a a) h (cutMul_mem b b) h]
  exact cut_add_mono (cutAdd_mem p q) (cutAdd_mem h h) (cutAdd_mem p q) (cutAdd_mem p q) (subId _) s

theorem squared_triangle (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (c : M.mem Z (NumberCuts M)) (u : M.sub X (CutOne M)) (v : M.sub Y (CutOne M))
    (w : M.sub Z (CutOne M)) :
    M.sub (squareChange M X Y) (twiceCut M (CutAdd M (squareChange M Z X) (squareChange M Z Y))) := by
  have p := separation_cut Z X
  have q := separation_cut Z Y
  have r := separation_cut X Y
  have h := separation_triangle a b c u v w
  exact subChain (mulRight r (cutAdd_mem p q) r h)
    (subChain (cut_left_scale_mono (cutAdd_mem p q) r (cutAdd_mem p q) h)
      (square_sum_bound p q (separation_bound c a w u) (separation_bound c b w v)))

theorem twice_rotate (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (c : M.mem Z (NumberCuts M)) (e : M.mem T (NumberCuts M)) :
    CutAdd M (twiceCut M (CutAdd M X Y)) (twiceCut M (CutAdd M Z T)) =
      twiceCut M (CutAdd M (CutAdd M X Z) (CutAdd M Y T)) := by
  unfold twiceCut
  rw [cut_add_rotate_four (cutAdd_mem a b) (cutAdd_mem a b) (cutAdd_mem c e) (cutAdd_mem c e),
    cut_add_rotate_four a b c e]

end IU881.Freeze
