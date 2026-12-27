import IU4101ThreeSortRoster

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101SignedBasis IU4101RawPayload
open IU4101BottomBoard IU4101BottomWords IU4101BottomRecords IU4101RectangleRows IU4101RectangleGuard
open IU4101InternalEnumeration IU4101TwoSortPhysical IU4101LookupPoolAlignment IU4101FirstSuccessorRecords
open IU4101TwoSortStage IU4101FirstSuccessorRestriction IU4101ThirdRecords IU4101ThirdTopPlacement IU4101ThreeSortPhysical IU4101ThreeSortRows IU4101ThreeSortStage
open IU4101ThreeSortRun IU4101ThreeSortLimit IU4101ThreeSortRoster IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortPoint
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 16000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem fixed_coordinate (e : Params M) {K x : M.obj}
    (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    {v : N M} (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L)
    {a k n m : M.obj} {j r : N M} (read : readCoord e.P j.v a k n m)
    (le : bound e.P (HasPaths e.P) j ≤ r) :
    RawTest (image e x (run e x v (S r))) a k n m ↔ RawTest (limit e x v) a k n m := by
  have qx := image_raw (x:=x) e raw za ia ja zv si sj (run e x v (S r))
  have yx := limit_in_X e x v
  have h := bound_spec e.P (HasPaths e.P) (fun h => h) hL j _ _ qx yx
    (agree_mono e.P _ le (limit_agrees e st steps hL r))
  rw [oldRow_test e.P read,oldRow_test e.P read,and_iff_right qx,and_iff_right yx] at h
  exact h

theorem limit_zero (e : Params M) {K x : M.obj} (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    {v : N M} (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L) (k : N M) :
    read M (lowerOf e.z (limit e x v)) k.v = outputAt (Aligned e.p) e.z x (finalLower e x v k) := by
  let p := view M (outputAt (Aligned e.p) e.z x (finalLower e x v k))
  let y := view M (read M (lowerOf e.z (limit e x v)) k.v)
  have pC : M.mem (outputAt (Aligned e.p) e.z x (finalLower e x v k)) (IU311Internal.Cantor M) :=
    payload_real (aligned_raw raw).1 _ _ _
  have pv : p.v = outputAt (Aligned e.p) e.z x (finalLower e x v k) :=
    congrArg Real.v (view_eq ⟨_,(M.power_spec _ _).mp pC⟩)
  have yv : y.v = read M (lowerOf e.z (limit e x v)) k.v :=
    congrArg Real.v (view_eq ⟨_,(M.power_spec _ _).mp (lower_of_real e.z (limit e x v) k)⟩)
  suffices h : y = p by rw [← yv,← pv,h]
  apply Real.by_bit
  intro n
  let j := coordOf e.P e.z k n (bit p n)
  let r := cp (S k) (bound e.P (HasPaths e.P) j)
  let X := image e x (run e x v (S r))
  have h : k < lo (frontL (run e x v (S r))) := tll (tll (next k) (cpL _ _)) (lengths (steps r)).1
  have e' := (st (S r)).1.base.lower_read k h
  rw [← final_lower_read e steps h] at e'
  have yx := image_raw (x:=x) e raw za ia ja zv si sj (run e x v (S r))
  have defines := fixed_coordinate e raw za ia ja zv si sj st steps hL
    (coord_of_read e.P za k n (bit p n)) (r:=r) (cpR _ _)
  have a : RawTest X e.z k.v n.v (bit p n).v := (rankzero_test e.P za zv yx k n _).mpr (by rw [e'])
  have h := (rankzero_test e.P za zv (limit_in_X e x v) k n _).mp (defines.mp a)
  exact (N.ext h).symm

theorem limit_first (e : Params M) {K x : M.obj} (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    {v : N M} (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L) (a b : N M) :
    requestBit (read M (limit e x v) e.i) a b =
      bit e.table (edgeIndex e.z e.i x e.r (finalLower e x v b) (finalMiddle e x v a)) := by
  let q := coordOf e.P e.i a b 0
  let r := cp (cp (S a) (S b)) (bound e.P (HasPaths e.P) q)
  have ua : a < lo (frontU (run e x v (S r))) :=
    tll (next a) (ll (ll (cpL (S a) (S b)) (cpL _ _)) (lengths (steps r)).2.1)
  have lb : b < lo (frontL (run e x v (S r))) :=
    tll (next b) (ll (ll (cpR (S a) (S b)) (cpL _ _)) (lengths (steps r)).1)
  have wrote := (st (S r)).1.base.edge a b ua lb
  rw [← final_lower_read e steps lb,← final_middle_read e steps ua] at wrote
  have eq := fixed_coordinate e raw za ia ja zv si sj st steps hL
    (coord_of_read e.P ia a b 0) (r:=r) (cpR _ _)
  apply exact_request_from_test
  exact (rankone_test e.P ia si (limit_in_X e x v) a b _).symm.trans
    (eq.symm.trans ((rankone_test e.P ia si (image_raw (x:=x) e raw za ia ja zv si sj _) a b _).trans
      (by rw [← wrote])))

theorem limit_second (e : Params M) {K x : M.obj} (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    {v : N M} (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L) (a b : N M) :
    requestBit (read M (limit e x v) e.j) a b =
      bit e.table (edgeIndex2 e.z e.i e.j x e.s (finalMiddle e x v b) (finalTop e x v a)) := by
  let q := coordOf e.P e.j a b 0
  let r := cp (cp (S a) (S b)) (bound e.P (HasPaths e.P) q)
  have ta : a < lo (frontT (run e x v (S r))) :=
    tll (next a) (ll (ll (cpL (S a) (S b)) (cpL _ _)) (lengths (steps r)).2.2)
  have ub : b < lo (frontU (run e x v (S r))) :=
    tll (next b) (ll (ll (cpR (S a) (S b)) (cpL _ _)) (lengths (steps r)).2.1)
  have wrote := (st (S r)).1.top_edge a b ta ub
  rw [← final_middle_read e steps ub,← final_top_read e steps ta] at wrote
  have eq := fixed_coordinate e raw za ia ja zv si sj st steps hL
    (coord_of_read e.P ja a b 0) (r:=r) (cpR _ _)
  apply exact_request_from_test
  exact (rankone_test e.P ja sj (limit_in_X e x v) a b _).symm.trans
    (eq.symm.trans ((rankone_test e.P ja sj (image_raw (x:=x) e raw za ia ja zv si sj _) a b _).trans
      (by rw [← wrote])))

theorem limit_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M} (dv : Num A v) :
    V A (fun t => limit e (x t) (v t)) := by
  let j := Num.norm (V.last A)
  let f : FnV A (fun t => diagonalN e (x t) (v t)) := diagonal_n_code e dx.up dv.up j
  let b : FnV A (fun t => diagonalBit e (x t) (v t)) := diagonal_bit_code e dx.up dv.up j
  exact rebuild_code (V.const e.P.a) (V.const e.P.I) (V.const e.P.B) (V.const e.P.L) f.graph b.tape

def output (e : Params M) (x : M.obj) (v : N M) :=
  render3 e.P.a e.z e.i e.j (Aligned e.p) x (limit e x v) e.r e.s e.table
    (finalLower e x v) (finalMiddle e x v) (finalTop e x v)

theorem output_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M} (dv : Num A v) :
    V A (fun t => output e (x t) (v t)) := by
  let j := Num.norm (V.last A)
  exact render3_code (V.const e.P.a) (V.const e.z) (V.const e.i) (V.const e.j)
    (V.const (Aligned e.p)) dx (limit_code e dx dv) (Num.const e.r) (Num.const e.s) (RV.const e.table)
    (lower_code e dx.up dv.up j) (middle_code e dx.up dv.up j) (top_code e dx.up dv.up j)

/-- The complete rendered physical output belongs to the next arbitrary
    Core, and retains every signed fusion row in the original basis. -/
theorem rendered_limit_core (e : Params M) {C K G c D Q x : M.obj}
    (basis : Refined e.P C e.B) (bank : RowBank e.P e.B e.z G c D e.O Q)
    (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    {v : N M} (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L) :
    M.mem (output e x v) e.P.X ∧ M.mem (output e x v) D ∧
      ∀ a : N M, IU4102.row e.B (signedRow (run e x v a)).v (output e x v) := by
  let Y := output e x v
  obtain ⟨yX,lr,mr,tr,rest⟩ := render3_actual (x:=x) e.r e.s e.table
    (lower_inside e x v) (middle_inside e x v) (top_inside e x v)
    (aligned_raw raw).1 za ia ja zv si sj (limit_in_X e x v)
  have yX : M.mem Y e.P.X := yX
  have row' (w : N M) : IU4102.row e.B w.v Y ↔ IU4102.row e.B w.v (limit e x v) := by
    refine rows_of_three_rectangles e.P basis za ia ja zv si sj (limit_in_X e x v) yX w
      (fun a _ => ?_) (fun a b _ _ => ?_) (fun a b _ _ => ?_) rest
    · have h : read M (lowerOf e.z Y) a.v = outputAt (Aligned e.p) e.z x (finalLower e x v a) :=
        (lower_of_read e.z Y a).trans (lr a)
      rw [limit_zero e raw za ia ja zv si sj st steps hL a,h]
      exact fun _ _ => Iff.rfl
    · rw [limit_first e raw za ia ja zv si sj st steps hL a b]
      exact exact_request_from_test _ _ _ _ _ ((rankone_test e.P ia si yX a b (0 : N M).v).symm.trans (mr a b))
    · rw [limit_second e raw za ia ja zv si sj st steps hL a b]
      exact exact_request_from_test _ _ _ _ _ ((rankone_test e.P ja sj yX a b (0 : N M).v).symm.trans (tr a b))
  have rows (a : N M) := (row' _).mpr (limit_in_row e basis raw za ia ja zv si sj st steps hL a)
  refine ⟨yX,(bank.exact_core Y yX).mpr ?_,rows⟩
  intro a
  exact (inherits (steps a) Y (rows (S a))).2

end IU4101ThreeSortPoint
