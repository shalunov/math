import IU881SquareExpansion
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

def blend (M : Model.{u}) (L R X Y : M.obj) :=
  CutAdd M (CutMul M L X) (CutMul M R Y)

theorem blend_mem (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M)) :
    M.mem (blend M L R X Y) (NumberCuts M) :=
  cutAdd_mem (cutMul_mem l a) (cutMul_mem r b)

theorem blend_bound (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (e : CutAdd M L R = CutOne M) (v : M.sub X (CutOne M)) (w : M.sub Y (CutOne M)) :
    M.sub (blend M L R X Y) (CutOne M) := by
  rw [← e]
  exact cut_add_mono (cutMul_mem l a) (cutMul_mem r b) l r (weakMul l a v) (weakMul r b w)

theorem blend_add (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M))
    (c : M.mem Z (NumberCuts M)) (t : M.mem T (NumberCuts M)) :
    blend M L R (CutAdd M X Y) (CutAdd M Z T) =
      CutAdd M (blend M L R X Z) (blend M L R Y T) := by
  unfold blend
  rw [cut_left_distrib l a b,cut_left_distrib r c t]
  exact cut_add_rotate_four (cutMul_mem l a) (cutMul_mem l b) (cutMul_mem r c) (cutMul_mem r t)

theorem blend_right (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M)) (c : M.mem Z (NumberCuts M)) :
    blend M L R (CutMul M X Z) (CutMul M Y Z) = CutMul M (blend M L R X Y) Z := by
  unfold blend
  rw [mulSum (cutMul_mem l a) (cutMul_mem r b) c,cut_mul_assoc l a c,cut_mul_assoc r b c]

/-- Conditional second moment equals the current square plus the
conditional squared increment, as an equality of internal lower cuts. -/
theorem binary_variance (l : M.mem L (NumberCuts M)) (r : M.mem R (NumberCuts M))
    (a : M.mem X (NumberCuts M)) (b : M.mem Y (NumberCuts M)) (c : M.mem Z (NumberCuts M))
    (e : CutAdd M L R = CutOne M) (v : M.sub X (CutOne M)) (w : M.sub Y (CutOne M))
    (t : M.sub Z (CutOne M)) (f : blend M L R X Y = Z) :
    CutAdd M (blend M L R (squareChange M X Z) (squareChange M Y Z)) (squareCut M Z) =
      blend M L R (squareCut M X) (squareCut M Y) := by
  have u := square_mem (separation_cut X Z)
  have y := square_mem (separation_cut Y Z)
  have s := square_mem c
  have ab := cutMul_mem a c
  have bb := cutMul_mem b c
  have o := subChain (weakMul c c t) t
  have hh := congrArg₂ (blend M L R) (square_expansion a c v t) (square_expansion b c w t)
  have i : blend M L R (squareCut M Z) (squareCut M Z) = squareCut M Z := by
    rw [blend,← mulSum l r s,e,unitMul s]
  change M.mem (squareChange M X Z) (NumberCuts M) at u
  change M.mem (squareChange M Y Z) (NumberCuts M) at y
  rw [blend_add l r u (cutAdd_mem ab ab) y (cutAdd_mem bb bb),blend_add l r ab ab bb bb,
    blend_right l r a b c,f,blend_add l r (square_mem a) s (square_mem b) s,i,
    ← cut_add_assoc (blend_mem l r u y) (cutMul_mem c c) (cutMul_mem c c)] at hh
  exact cancel_sum_equality (cutAdd_mem (blend_mem l r u y) s)
    (blend_mem l r (square_mem a) (square_mem b)) s
    (blend_bound l r (square_mem a) (square_mem b) e
      (subChain (weakMul a a v) v) (subChain (weakMul b b w) w)) o hh

end IU881.Freeze
