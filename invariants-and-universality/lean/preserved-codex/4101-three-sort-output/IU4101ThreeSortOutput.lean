import IU4101ThreeSortPoint
import IU4101ThirdEquivalence

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101SignedBasis IU4101RawPayload
open IU4101BottomBoard IU4101BottomWords IU4101BottomRecords IU4101RectangleRows IU4101RectangleGuard
open IU4101InternalEnumeration IU4101TwoSortPhysical IU4101LookupPoolAlignment IU4101FirstSuccessorRecords
open IU4101ResidualScript IU4101FiniteBasis IU4101DualSuccessorPlacement
open IU4101TwoSortStage IU4101FirstSuccessorRestriction IU4101ThirdRecords IU4101ThirdTopPlacement
open IU4101ThreeSortPhysical IU4101ThreeSortRows IU4101ThreeSortStage IU4101ThreeSortRun IU4101ThreeSortLimit
open IU4101ThreeSortRoster IU4101ThreeSortPoint IU4101ThirdKernel IU4101ThirdEquivalence IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortOutput
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 26000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem rendered_row_iff_limit (e : Params M) {C K x : M.obj}
    (basis : Refined e.P C e.B) (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    {v : N M} (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L) (w : N M) :
    IU4102.row e.B w.v (output e x v) ↔ IU4102.row e.B w.v (limit e x v) := by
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
  exact row' w

theorem limit_row_at (e : Params M) {C K x : M.obj}
    (basis : Refined e.P C e.B) (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j)
    {v : N M} (st : ∀ n, Legal e x (run e x v n)) (steps : Steps e x v)
    (hL : HasPaths e.P → Unbounded e.P.L) (w : N M) :
    let n := stageBound e.P (HasPaths e.P) w
    IU4102.row e.B w.v (limit e x v) ↔ IU4102.row e.B w.v (image e x (run e x v (S n))) := by
  let n := stageBound e.P (HasPaths e.P) w
  let a := image e x (run e x v (S n))
  let b := limit e x v
  have ha : M.mem a e.P.X := image_raw e raw za ia ja zv si sj _
  have hb : M.mem b e.P.X := limit_in_X e x v
  have agree := limit_agrees e st steps hL n
  change IU4102.row e.B w.v b ↔ IU4102.row e.B w.v a
  rw [basis.rows,basis.rows,and_iff_right ha,and_iff_right hb]
  unfold AllTests Test
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro ih
  apply imp_congr_right
  intro _
  rw [basis.signed_rows,basis.signed_rows,and_iff_right ha,and_iff_right hb]
  have k := bound_spec e.P (HasPaths e.P) (fun h => h) hL (lo (pred (look w i))) a b ha hb
    (agree_mono e.P _ (stage_bounded e.P (HasPaths e.P) ih) agree)
  unfold signed
  split
  · exact k.symm
  · exact not_congr k.symm

def data (e : Params M) (w : N M) (x : M.obj) : Data M :=
  let v := leastStart e x w
  ⟨x,limit e x v,finalLower e x v,finalMiddle e x v,finalTop e x v⟩

def result (e : Params M) (w : N M) (x : M.obj) := output e x (leastStart e x w)

theorem data_renders (e : Params M) (w : N M) (x : M.obj) :
    result e w x = fullRender e.P (Aligned e.p) e.z e.i e.j e.r e.s e.table (data e w x) := rfl

theorem result_code (e : Params M) {w : Γ → N M} (dw : Num A w)
    {x : Γ → M.obj} (dx : V A x) : V A (fun t => result e (w t) (x t)) :=
  output_code e dx (least_start_code e dx dw)

theorem actual_result (e : Params M) {C G c D Q K : M.obj}
    (basis : Refined e.P C e.B) (h : Coordinates e.P e.z e.i e.j)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.O Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (lookup : UniformLookup e.table) (sectors : e.r ≠ e.s)
    {q : M.obj} (qx : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q)
    (x : M.obj) (xX : M.mem x e.P.X) :
    M.mem (result e w x) D ∧ IU4102.row e.B w.v (result e w x) ∧
      Complete e.P (Aligned e.p) e.z e.i e.j (data e w x) := by
  obtain ⟨start,_,st,steps⟩ := actual_three_run (x:=x) e basis h.zero_mem h.first_mem h.second_mem
    h.zero_void h.first_succ h.second_succ chart dense bank sections raw hL lookup sectors qx w qw
  have core := rendered_limit_core e basis bank raw h.zero_mem h.first_mem h.second_mem h.zero_void
    h.first_succ h.second_succ st steps hL
  let v := leastStart e x w
  have zero : run e x v 0 = v :=
    iter_zero v (fun n m => least_step_code e (V.const x) n m)
  have haveRow := core.2.2 0
  rw [zero] at haveRow
  refine ⟨core.2.1,start.2 _ haveRow,?_⟩
  exact ⟨xX,limit_in_X e x v,lower_inside e x v,middle_inside e x v,top_inside e x v,
    final_lower_complete e steps,final_middle_complete e st steps,final_top_complete e st steps⟩

theorem actual_model_graph (e : Params M) {C G c D Q K : M.obj}
    (basis : Refined e.P C e.B) (h : Coordinates e.P e.z e.i e.j)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.O Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (lookup : UniformLookup e.table) (sectors : e.r ≠ e.s)
    {q : M.obj} (qx : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) :
    ∃ g, IU4102.graph g (IU4102.el e.P.X) (IU4102.el D) ∧
      (∀ x y, IU4102.val g x y ↔ M.mem x e.P.X ∧ y = result e w x) ∧
      (∀ x y, IU4102.val g x y → IU4102.row e.B w.v y ∧
        Complete e.P (Aligned e.p) e.z e.i e.j (data e w x)) := by
  let f := actual_result e basis h chart dense bank sections raw hL lookup sectors qx w qw
  obtain ⟨g,gg,vg⟩ := graph_exact e.P.X (P:=IU4102.el D)
    (result_code e (Num.const w) (V.root M)) (fun x h => (f x h).1)
  exact ⟨g,gg,vg,fun x y h => ((vg x y).mp h).2.symm ▸ (f x ((vg x y).mp h).1).2⟩

end IU4101ThreeSortOutput
