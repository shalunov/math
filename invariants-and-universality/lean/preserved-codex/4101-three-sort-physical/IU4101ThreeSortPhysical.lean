import IU4101ThirdTopPlacement
import IU4101TwoSortPhysical

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101BottomBoard IU4101BottomRecords IU4101FirstSuccessorRestriction
open IU4101ThirdTopPlacement IU4101ThirdRestriction IU4101MiddleLabel IU4101TwoSortPhysical IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortPhysical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 5000000
set_option maxRecDepth 9800
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Edge2 (z i j D : M.obj) (rank : N M) (table : Real M) (upper lower : N M) :=
  bit table (edgeIndex2 z i j D rank lower upper) = 1

theorem edge_index2_code {z i j D : Γ → M.obj} {r l u : Γ → N M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D) (dr : Num A r) (dl : Num A l) (du : Num A u) :
    Num A (fun t => edgeIndex2 (z t) (i t) (j t) (D t) (r t) (l t) (u t)) :=
  field_word_code dr dl.lo (label_code dl).hi du.lo
    (restrict_record2_code dz di dj dd (middle_word_code dl) du).hi

theorem edge2_code {z i j D : Γ → M.obj} {r l u : Γ → N M} {t : Γ → Real M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D) (dr : Num A r)
    (dt : RV A t) (du : Num A u) (dl : Num A l) :
    IU823FO.D A (fun a => Edge2 (z a) (i a) (j a) (D a) (r a) (t a) (u a) (l a)) :=
  (dt.bit.call (edge_index2_code dz di dj dd dr dl du)).eq (Num.const 1)

def mask2 (z i j D : M.obj) (r : N M) (table : Real M) (lower : Fn M) (up : N M) :=
  IU311Internal.cut M M.omega (fun k => Edge2 z i j D r table up (lower (asN M k)))

theorem mask2_code {z i j D : Γ → M.obj} {r up : Γ → N M} {t : Γ → Real M} {lo : Γ → Fn M}
    (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D) (dr : Num A r) (dt : RV A t)
    (dl : FnV A lo) (du : Num A up) :
    V A (fun x => mask2 (z x) (i x) (j x) (D x) (r x) (t x) (lo x) (up x)) :=
  IU311Internal.vCut (V.const _) (edge2_code dz.up di.up dj.up dd.up dr.up dt.up du.up
    (dl.up.call (Num.norm (V.last A))))

theorem mask2_spec (z i j D : M.obj) (r : N M) (table : Real M) {lo : Fn M}
    (hl : Inside lo) (up : N M) :
    IU4102.sub (mask2 z i j D r table lo up) M.omega ∧
    ∀ k : N M, M.mem k.v (mask2 z i j D r table lo up) ↔ Edge2 z i j D r table up (lo k) := by
  unfold mask2
  have h := IU311Internal.mem_cut M.omega (edge2_code (V.const z) (V.const i) (V.const j) (V.const D)
    (Num.const r) (RV.const table) (Num.const up) ((FnV.fixed hl).call (Num.norm (V.root M))))
  refine ⟨fun k hk => ((h _).mp hk).1,fun k => ?_⟩
  rw [h,and_iff_right k.ok,asN_v]

def maskBank2 (z i j D : M.obj) (r : N M) (table : Real M) (lower upper : Fn M) :=
  graphSet M.omega (fun a => mask2 z i j D r table lower (upper (asN M a)))

theorem mask_bank2_code {z i j D : Γ → M.obj} {r : Γ → N M} {t : Γ → Real M}
    {lo up : Γ → Fn M} (dz : V A z) (di : V A i) (dj : V A j) (dd : V A D)
    (dr : Num A r) (dt : RV A t) (dl : FnV A lo) (du : FnV A up) :
    V A (fun x => maskBank2 (z x) (i x) (j x) (D x) (r x) (t x) (lo x) (up x)) :=
  graphSet_code (V.const _) (mask2_code dz.up di.up dj.up dd.up dr.up dt.up dl.up
    (du.up.call (Num.norm (V.last A))))

theorem mask_bank2_spec (z i j D : M.obj) (r : N M) (table : Real M) {lower upper : Fn M}
    (lo : Inside lower) (up : Inside upper) :
    IU4102.graph (maskBank2 z i j D r table lower upper)
      (IU4102.el M.omega) (fun S => IU4102.sub S M.omega) ∧
    ∀ a b : N M, M.mem b.v (read M (maskBank2 z i j D r table lower upper) a.v) ↔
      Edge2 z i j D r table (upper a) (lower b) := by
  obtain ⟨g,eg⟩ := built_graph M.omega
    (P:=fun S => IU4102.sub S M.omega)
    (mask2_code (V.const z) (V.const i) (V.const j) (V.const D) (Num.const r) (RV.const table)
      (FnV.fixed lo) ((FnV.fixed up).call (Num.norm (V.root M))))
    (fun a _ => (mask2_spec z i j D r table lo (upper (asN M a))).1)
  refine ⟨g,fun a b => ?_⟩
  have v := (eg _ _).mpr ⟨a.ok,by rw [asN_v]⟩
  unfold maskBank2
  rw [read_old g v]
  exact (mask2_spec z i j D r table lo _).2 b

def render3 (a z i j p x base : M.obj) (rank1 rank2 : N M) (table : Real M) (low mid top : Fn M) :=
  patch a j (render a z i p x base rank1 table low mid) (maskBank2 z i j x rank2 table mid top)

theorem render3_code {a z i j p x base : Γ → M.obj} {r s : Γ → N M} {t : Γ → Real M}
    {lo mid up : Γ → Fn M}
    (da : V A a) (dz : V A z) (di : V A i) (dj : V A j) (dp : V A p) (dx : V A x)
    (db : V A base) (dr : Num A r) (ds : Num A s) (dt : RV A t)
    (dl : FnV A lo) (dm : FnV A mid) (du : FnV A up) :
    V A (fun g => render3 (a g) (z g) (i g) (j g) (p g) (x g) (base g)
      (r g) (s g) (t g) (lo g) (mid g) (up g)) :=
  patch_fo da dj (render_code da dz di dp dx db dr dt dl dm) (mask_bank2_code dz di dj dx ds dt dm du)

/-- Actual simultaneous three-sort embedding into the unchanged
    original raw carrier, with exact two adjacent bit readouts and
    all other coordinates inherited from the same prototype. -/
theorem render3_actual {P : RawPlan M} {z i j p K x base : M.obj}
    (r s : N M) (table : Real M) {low mid top : Fn M}
    (hl : Inside low) (hm : Inside mid) (ht : Inside top)
    (raw : IU311Internal.Raw M p K)
    (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j)
    (baseX : M.mem base P.X) :
    let y := render3 P.a z i j p x base r s table low mid top
    M.mem y P.X ∧
    (∀ k : N M, (IU4101ProductRows.zeroEncode (read M (read M y z) k.v)).v =
      outputAt p z x (low k)) ∧
    (∀ a b : N M, RawTest y i a.v b.v (0 : N M).v ↔ Edge z i x r table (mid a) (low b)) ∧
    (∀ a b : N M, RawTest y j a.v b.v (0 : N M).v ↔ Edge2 z i j x s table (top a) (mid b)) ∧
    ∀ l, M.mem l P.a → l ≠ z → l ≠ i → l ≠ j → read M y l = read M base l := by
  let before := render P.a z i p x base r table low mid
  let F := maskBank2 z i j x s table mid top
  let y := patch P.a j before F
  obtain ⟨X,roster,e,rest⟩ := render_actual (x:=x) r table hl hm raw za ia zv si baseX
  have bx : M.mem before P.X := X
  have br := (P.raw _).mp bx
  have bits := mask_bank2_spec z i j x s table hm ht
  have yr := patch_successor_raw br sj bits.1
  have zj : z ≠ j := fun e => zv i (e.symm ▸ (sj i).mpr (.inr rfl))
  have ij : i ≠ j := fun e => IU4101.irref P.H j (e ▸ (sj i).mpr (.inr rfl))
  refine ⟨(P.raw _).mpr yr,fun k => ?_,fun a b => ?_,fun a b => ?_,fun l la lz li lj => ?_⟩
  · change (IU4101ProductRows.zeroEncode (read M (read M y z) k.v)).v = _
    unfold y
    rw [patch_read_other za zj]
    exact roster k
  · exact (patch_other_test ia ij br).trans (e a b)
  · change RawTest y j a.v b.v (0 : N M).v ↔ _
    have iy : read M y j = F := patch_read_same ja
    have v : IU4102.val y j F := iy ▸ legal_read_old yr.family ja
    have v' := legal_read_old bits.1 a.ok
    exact (rawTestBit yr v v' sj).trans (bits.2 _ _)
  · exact (patch_read_other la lj).trans (rest l la lz li)

end IU4101ThreeSortPhysical
