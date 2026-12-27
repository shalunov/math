import IU881DistanceCut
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

def squareCut (M : Model.{u}) (X : M.obj) := CutMul M X X
def squareChange (M : Model.{u}) (X Y : M.obj) := squareCut M (separationCut M X Y)

theorem squareV (a : V A f) : V A (fun t => squareCut M (f t)) := vCutOp true a a
theorem square_mem (a : M.mem X (NumberCuts M)) : M.mem (squareCut M X) (NumberCuts M) :=
  cutMul_mem a a
theorem UnitRail.square (p : UnitRail M P) : UnitRail M (fun z => squareCut M (P z)) := p.mul p

theorem square_change_V (a : V A f) (b : V A g) :
    V A (fun t => squareChange M (f t) (g t)) := squareV (separationV a b)

theorem UnitRail.change (p : UnitRail M P) (q : UnitRail M Q) :
    UnitRail M (fun z => squareChange M (P z) (Q z)) := (p.separation q).square

theorem expansion_aux (a : M.mem X (NumberCuts M)) (c : M.mem T (NumberCuts M))
    (u : CutAdd M T X = Y) :
    CutAdd M (squareCut M T) (CutAdd M (CutMul M X Y) (CutMul M X Y)) =
    CutAdd M (squareCut M X) (squareCut M Y) := by
  subst Y
  have p := square_mem a
  have q := square_mem c
  have v := cutMul_mem a c
  have z := cutAdd_mem v p
  change CutAdd M (squareCut M T) _ = CutAdd M (squareCut M X)
    (CutMul M (CutAdd M T X) (CutAdd M T X))
  rw [mulSum c a (cutAdd_mem c a),cut_left_distrib c c a,cut_left_distrib a c a,cutMul_comm c a]
  change CutAdd M (squareCut M T)
    (CutAdd M (CutAdd M (CutMul M X T) (squareCut M X)) (CutAdd M (CutMul M X T) (squareCut M X))) =
    CutAdd M (squareCut M X)
      (CutAdd M (CutAdd M (squareCut M T) (CutMul M X T)) (CutAdd M (CutMul M X T) (squareCut M X)))
  rw [← cut_add_assoc q z z,← cut_add_assoc q v p,cutAdd_comm (cutAdd_mem q v) p,
    cut_add_assoc p (cutAdd_mem q v) z]

theorem square_expansion (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (u : M.sub X (CutOne M)) (v : M.sub Y (CutOne M)) :
    CutAdd M (squareChange M X Y) (CutAdd M (CutMul M X Y) (CutMul M X Y)) =
      CutAdd M (squareCut M X) (squareCut M Y) := by
  unfold squareChange separationCut
  split
  · rename_i h
    exact expansion_aux a (slack_cut X Y) (slack_exact a b h v)
  rename_i h
  rw [cutMul_comm a b,cutAdd_comm (square_mem a) (square_mem b)]
  exact expansion_aux b (slack_cut Y X) (slack_exact b a ((cut_comparable a b).resolve_left h) u)

theorem cancel_sum_equality (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (c : M.mem T (NumberCuts M)) (v : M.sub Y (CutOne M)) (u : M.sub T (CutOne M))
    (h : CutAdd M X T = CutAdd M Y T) : X = Y := by
  have w : M.sub X Y := by
    apply Classical.byContradiction
    intro no
    obtain ⟨q,e⟩ := reserve_gap a b no
    have k := rationalCut_mem q
    have l := cut_add_mono (cutAdd_mem b k) c a c e (subId _)
    rw [cut_add_assoc b k c,cutAdd_comm k c,← cut_add_assoc b c k,h] at l
    have r := cut_add_mono b c (rationalCut_mem (qOne M)) (rationalCut_mem (qOne M)) v u
    rw [cut_add_rational] at r
    exact cut_rat_bounded_no_absorption (cutAdd_mem b c) r q l
  exact eqSub w (bounded_cut_cancel _ _ _ b a c v (subChain w v) u (by rw [h]; exact subId _))

end IU881.Freeze
