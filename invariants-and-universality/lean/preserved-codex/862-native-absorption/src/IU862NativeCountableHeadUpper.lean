import IU862NativeRationalSlice
import IU862NativeRationalCountableOpen

/-! The exact numeric cut bound on the natural-index roster carried
by the physical first-row labels. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7300

private theorem slice_add_interchange {a b c d : M.obj}
    (ha : M.mem a (NumberCuts M)) (hb : M.mem b (NumberCuts M))
    (hc : M.mem c (NumberCuts M)) (hd : M.mem d (NumberCuts M)) :
    CutAdd M (CutAdd M a b) (CutAdd M c d) =
      CutAdd M (CutAdd M a c) (CutAdd M b d) := by
  calc
    _ = CutAdd M a (CutAdd M b (CutAdd M c d)) := cut_add_assoc ha hb (cutAdd_mem hc hd)
    _ = CutAdd M a (CutAdd M c (CutAdd M b d)) := by
      have comm : CutAdd M b c = CutAdd M c b := cut_op_comm false hb hc
      rw [← cut_add_assoc hb hc hd, comm, cut_add_assoc hc hb hd]
    _ = _ := (cut_add_assoc ha hc (cutAdd_mem hb hd)).symm

theorem sumTo_head_grid_upper {J W H K : M.obj}
    (mJ : Maps M M.omega (NumberCuts M) J)
    (mW : Maps M M.omega (NumberCuts M) W)
    (mH : Maps M M.omega (NumberCuts M) H)
    (hk : M.mem K (NumberCuts M))
    (localBound : ∀ i : N M,
      M.sub (read M J i.v) (CutAdd M (CutMul M K (read M W i.v)) (read M H i.v)))
    (n : N M) :
    M.sub (SumTo M J n) (CutAdd M (CutMul M K (SumTo M W n)) (SumTo M H n)) := by
  apply D.ind (r := fun n => M.sub (SumTo M J n)
    (CutAdd M (CutMul M K (SumTo M W n)) (SumTo M H n))) _ _ _ n
  · let i := Num.norm (V.root M)
    exact dSub (vSumTo (V.const J) i)
      (vCutOp false (vCutOp true (V.const K) (vSumTo (V.const W) i))
        (vSumTo (V.const H) i))
  · rw [sumTo_zero mJ, sumTo_zero mW, sumTo_zero mH, cut_mul_zero hk,
      cut_add_zero (numerical_zero M)]
    exact fun _ h => h
  · intro i ih
    have sw := sumTo_mem mW i
    have sh := sumTo_mem mH i
    have w := mW.2 _ i.ok
    have h := mH.2 _ i.ok
    have left := cut_add_mono (sumTo_mem mJ i) (mJ.2 _ i.ok)
      (cutAdd_mem (cutMul_mem hk sw) sh) (cutAdd_mem (cutMul_mem hk w) h)
      ih (localBound i)
    rw [slice_add_interchange (cutMul_mem hk sw) sh (cutMul_mem hk w) h,
      ← cut_left_distrib hk sw w] at left
    rw [sumTo_succ mJ, sumTo_succ mW, sumTo_succ mH]
    exact left

theorem countable_head_grid_upper {J W H K : M.obj}
    (mJ : Maps M M.omega (NumberCuts M) J)
    (mW : Maps M M.omega (NumberCuts M) W)
    (mH : Maps M M.omega (NumberCuts M) H)
    (hk : M.mem K (NumberCuts M))
    (terms : ∀ i : N M, ∃ b h,
      M.mem b (NumberCuts M) ∧ M.sub b (CutOne M) ∧
      ((h = M.empty ∧ M.sub b K) ∨ h = CutOne M) ∧
      read M J i.v = CutMul M (read M W i.v) b ∧
      read M H i.v = CutMul M (read M W i.v) h)
    (norm : CountableCutSum M W = CutOne M) :
    M.sub (CountableCutSum M J) (CutAdd M K (CountableCutSum M H)) := by
  have localBound (i : N M) :
      M.sub (read M J i.v) (CutAdd M (CutMul M K (read M W i.v)) (read M H i.v)) := by
    obtain ⟨b,h,mb,ub,split,j,h'⟩ := terms i
    have w := mW.2 _ i.ok
    have comm : CutMul M K (read M W i.v) = CutMul M (read M W i.v) K := cut_op_comm true hk w
    rw [j,h',comm]
    exact weighted_high_cell w mb hk ub split
  intro q hq
  obtain ⟨n, hn⟩ := (countableCutSum_has J q).mp hq
  have t := sumTo_head_grid_upper mJ mW mH hk localBound n q hn
  have wlim : M.sub (SumTo M W n) (CutOne M) := by
    intro y hy
    rw [← norm]
    exact (countableCutSum_has W y).mpr ⟨n,hy⟩
  have hlim : M.sub (SumTo M H n) (CountableCutSum M H) :=
    fun y hy => (countableCutSum_has H y).mpr ⟨n,hy⟩
  have up := cut_add_mono (cutMul_mem hk (sumTo_mem mW n)) (sumTo_mem mH n)
    (cutMul_mem hk (cutOne_mem M)) (countableCutSum_mem mH)
    (cut_mul_mono_right_slice hk (sumTo_mem mW n) (cutOne_mem M) wlim)
    hlim q t
  rwa [cut_mul_one hk] at up


end IU862.Native.Arithmetic
end
