import IU4101ThreeSortRun

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101BottomBoard IU4101BottomRecords IU4101FirstSuccessorRecords IU4101ThirdRecords IU4101LookupPoolAlignment
open IU4101TwoSortCoverage IU4101TwoSortStage IU4101RectangleRows IU4101ResidualScript
open IU4101ThreeSortPhysical IU4101ThreeSortOpenStep IU4101ThreeSortRows IU4101ThreeSortStage IU4101ThreeSortRun
open IU4101ThreeSortJoint IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortNormal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Clean (e : Params M) (x : M.obj) (v : N M) :=
  Distinct (outputAt (Aligned e.p) e.z x) (frontL v) ∧
  Distinct (packedRecord e.z e.i x) (frontU v) ∧
  (∀ j : N M, j < lo (frontU v) → Valid e.z e.i x (look (frontU v) j)) ∧
  Distinct (packed2 e.z e.i e.j x) (frontT v) ∧
  (∀ j : N M, j < lo (frontT v) → Valid2 e.z e.i e.j x (look (frontT v) j))

theorem legal_iff (e : Params M) {K x : M.obj} (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j) (v : N M) :
    Legal e x v ↔ Clean e x v ∧ IU4102.row e.B (signedRow v).v (image e x v) := by
  let y := image e x v
  obtain ⟨yX,lr,mr,tr,_⟩ := render3_actual (x:=x) e.r e.s e.table
    (frontier_inside (frontL v)) (frontier_inside (frontU v)) (frontier_inside (frontT v))
    (aligned_raw raw).1 za ia ja zv si sj (residual_raw e.P (scriptF v) (scriptB v))
  change M.mem y e.P.X at yX
  constructor
  · rintro ⟨h,row⟩
    exact ⟨⟨h.base.lower_diff,h.base.upper_diff,h.base.upper_valid,h.top_diff,h.top_valid⟩,row⟩
  · rintro ⟨⟨l,u,uv,t,tv⟩,row⟩
    refine ⟨⟨⟨l,u,uv,?_,?_⟩,t,tv,?_⟩,row⟩
    · intro d _
      rw [lower_of_read]
      exact lr d
    · intro d k _ _
      symm
      exact exact_request_from_test _ _ _ _ _ ((rankone_test e.P ia si yX d k (0 : N M).v).symm.trans (mr d k))
    · intro d k _ _
      symm
      exact exact_request_from_test _ _ _ _ _ ((rankone_test e.P ja sj yX d k (0 : N M).v).symm.trans (tr d k))

def Uniform (e : Params M) (n h : N M) :=
  ∀ a b, IU4102.row e.B h.v a → IU4102.row e.B h.v b → Agree e.P (HasPaths e.P) a b n

def Included (e : Params M) (v w : N M) :=
  ∀ a, IU4102.row e.B v.v a → IU4102.row e.B w.v a

def IncludedOpen (e : Params M) (n v w : N M) :=
  ∀ a, IU4102.row e.B (signedRow w).v a →
    IU4102.row e.B (signedRow v).v a ∧ M.mem a (read M e.O n.v)

def Fixed (e : Params M) (n v w : N M) :=
  Initial (frontL v) (frontL w) ∧ Initial (frontU v) (frontU w) ∧ Initial (frontT v) (frontT w) ∧
    n ≤ lo (frontL w) ∧ n ≤ lo (frontU w) ∧ n ≤ lo (frontT w) ∧
    Uniform e n (signedRow w) ∧ IncludedOpen e n v w

theorem uniform_iff (e : Params M) (x : M.obj) (n v : N M)
    (h : IU4102.row e.B (signedRow v).v (image e x v)) :
    Secures (P:=e.P) e.B (image e x v) (HasPaths e.P) n (signedRow v) ↔ Uniform e n (signedRow v) := by
  refine ⟨fun s a b ra rb => ⟨?_,?_⟩,fun u => ⟨h,fun a ha => u _ _ h ha⟩⟩
  · intro path j jh
    exact ((s.2 a ra).1 path j jh).symm.trans ((s.2 b rb).1 path j jh)
  · intro j jh
    exact ((s.2 a ra).2 j jh).symm.trans ((s.2 b rb).2 j jh)

theorem transition_iff (e : Params M) (x : M.obj) (n v w : N M) :
    Transition e x n v w ↔ Legal e x w ∧ Fixed e n v w ∧
      Occurs (outputAt (Aligned e.p) e.z x) (frontL w) n ∧
      Occurs (packedRecord e.z e.i x) (frontU w) (midTarget e.z e.i x n) ∧
      Occurs (packed2 e.z e.i e.j x) (frontT w) (topTarget e.z e.i e.j x n) := by
  constructor
  · rintro ⟨h,a,b,c,ha,hb,hc,ol,ou,ot,s,prev⟩
    exact ⟨h,⟨a,b,c,ha,hb,hc,(uniform_iff e x n w h.2).mp s,prev⟩,ol,ou,ot⟩
  · rintro ⟨h,⟨a,b,c,ha,hb,hc,s,prev⟩,ol,ou,ot⟩
    exact ⟨h,a,b,c,ha,hb,hc,ol,ou,ot,(uniform_iff e x n w h.2).mpr s,prev⟩

theorem uniform_code (e : Params M) {n h : Γ → N M} (dn : Num A n) (dh : Num A h) :
    IU823FO.D A (fun x => Uniform e (n x) (h x)) := by
  apply IU823FO.D.all
  apply IU823FO.D.all
  let a := (V.last A).up
  let b := V.last A.up
  exact (row_code (V.const e.B) dh.up.up.v a).imp
    ((row_code (V.const e.B) dh.up.up.v b).imp (agree_code e.P (HasPaths e.P) a b dn.up.up))

theorem included_code (e : Params M) {v w : Γ → N M} (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun x => Included e (v x) (w x)) := by
  apply IU823FO.D.all
  let y := V.last A
  exact (row_code (V.const e.B) dv.up.v y).imp (row_code (V.const e.B) dw.up.v y)

theorem included_open_code (e : Params M) {n v w : Γ → N M}
    (dn : Num A n) (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun x => IncludedOpen e (n x) (v x) (w x)) := by
  apply IU823FO.D.all
  let y := V.last A
  exact (row_code (V.const e.B) dw.up.hi.hi.hi.lo.v y).imp
    ((row_code (V.const e.B) dv.up.hi.hi.hi.lo.v y).and (y.mem ((V.const e.O).rd dn.up.v)))

theorem fixed_code (e : Params M) {n v w : Γ → N M} (dn : Num A n) (dv : Num A v)
    (dw : Num A w) : IU823FO.D A (fun x => Fixed e (n x) (v x) (w x)) :=
  (initial_code dv.lo dw.lo).and ((initial_code dv.hi.lo dw.hi.lo).and
    ((initial_code dv.hi.hi.lo dw.hi.hi.lo).and ((dn.le dw.lo.lo).and ((dn.le dw.hi.lo.lo).and ((dn.le dw.hi.hi.lo.lo).and
      ((uniform_code e dn dw.hi.hi.hi.lo).and (included_open_code e dn dv dw)))))))

end IU4101ThreeSortNormal
