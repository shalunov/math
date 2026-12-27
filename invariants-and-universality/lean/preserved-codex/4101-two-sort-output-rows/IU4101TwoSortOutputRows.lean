import IU4101TwoSortFamily

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101TwoSortPhysical IU4101TwoSortRun IU4101TwoSortLimit IU4101TwoSortPoint
open IU4101TwoSortStage IU4101RectangleRows IU4101ResidualScript IU4101LookupPoolAlignment
open IU4101InternalEnumeration IU4101FirstSuccessorRestriction IU4101FiniteBasis IU4101SignedBasis IU4102.Native Classical
noncomputable section
namespace IU4101TwoSortOutputRows
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 22000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

private theorem request_eq (A : M.obj) (j k : N M) (t : Real M) (i : N M)
    (h : requestBit A j k = 1 ↔ bit t i = 1) : requestBit A j k = bit t i := by
  unfold requestBit bit at *
  by_cases a : M.mem k.v (read M A j.v) <;> by_cases b : M.mem i.v t.v
  · simp [a,b]
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b]

theorem rendered_row_iff_limit (e : Params M) {C K : M.obj}
    (basis : Refined e.P C e.B) (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z)
    (one : IU4102.succ e.z e.s) {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (hL : HasPaths e.P → Unbounded e.P.L) (w : N M) :
    let Y := render e.P.a e.z e.s (Aligned e.p) e.x (limit e tar v)
      e.rank e.table (finalLower e tar v) (finalUpper e tar v)
    IU4102.row e.B w.v Y ↔ IU4102.row e.B w.v (limit e tar v) := by
  let Y := render e.P.a e.z e.s (Aligned e.p) e.x (limit e tar v)
    e.rank e.table (finalLower e tar v) (finalUpper e tar v)
  obtain ⟨yX,lr,ur,rest⟩ := render_actual (x:=e.x) e.rank e.table
    (final_lower_inside e ht v) (final_upper_inside e ht v) (aligned_raw raw).1 za sa zv one (limit_in_X e tar v)
  have yX : M.mem Y e.P.X := yX
  refine row_of_rectangles e.P basis za sa zv one (limit_in_X e tar v) yX w
    (fun j _ n _ => ?_) (fun j k _ _ => ?_) rest
  · rw [limit_zero e raw za sa zv one ht v st steps hL j,lower_of_read,lr j]
  · rw [limit_one e raw za sa zv one ht v st steps hL j k]
    exact request_eq _ _ _ _ _ ((rankone_test e.P sa one yX j k (0 : N M).v).symm.trans (ur j k))

/-- Every observation of the final raw point is already determined by a
    prescribed actual finite stage, computed from that signed basis word.
    The bound is the same internal numerical function for all source x. -/
theorem limit_row_at (e : Params M) {C K : M.obj}
    (basis : Refined e.P C e.B) (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z)
    (one : IU4102.succ e.z e.s) {tar : Fn M} (ht : Inside tar) (v : N M)
    (st : ∀ n, Legal e (run e tar v n))
    (steps : ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)))
    (hL : HasPaths e.P → Unbounded e.P.L) (w : N M) :
    let n := stageBound e.P (HasPaths e.P) w
    IU4102.row e.B w.v (limit e tar v) ↔ IU4102.row e.B w.v (image e (run e tar v (S n))) := by
  let n := stageBound e.P (HasPaths e.P) w
  let x := image e (run e tar v (S n))
  let y := limit e tar v
  have hx : M.mem x e.P.X := image_raw e raw za sa zv one _
  have hy : M.mem y e.P.X := limit_in_X e tar v
  have a := limit_agrees e ht v st steps hL n
  change IU4102.row e.B w.v y ↔ IU4102.row e.B w.v x
  rw [basis.rows,basis.rows,and_iff_right hx,and_iff_right hy]
  unfold AllTests Test
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro jh
  apply imp_congr_right
  intro _
  rw [basis.signed_rows,basis.signed_rows,and_iff_right hx,and_iff_right hy]
  have k := bound_spec e.P (HasPaths e.P) (fun h => h) hL (lo (pred (look w j))) x y hx hy
    (agree_mono e.P _ (stage_bounded e.P (HasPaths e.P) jh) a)
  unfold signed
  split
  · exact k.symm
  · exact not_congr k.symm

end IU4101TwoSortOutputRows
