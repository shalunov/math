import IU4101ThreeSortJoint

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101FiniteBasis IU4101SignedBasis IU4101RawPayload IU4101BottomBoard IU4101BottomRecords
open IU4101TwoSortPhysical IU4101RectangleRows IU4101RectangleGuard IU4101TwoSortOpenStep
open IU4101TwoSortStage IU4101TwoSortCoverage IU4101DualSuccessorPlacement IU4101LookupPoolAlignment
open IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction IU4101ThirdRecords IU4101ThirdTopPlacement
open IU4101ThreeSortPhysical IU4101ThreeSortRectangle IU4101ThreeSortRows IU4101ThreeSortOpenStep
open IU4101ThreeSortCoverage IU4101ResidualScript IU4101ThreeSortScript IU4101ThreeSortJoint
open IU4101InternalEnumeration IU4102.Native Classical
noncomputable section
namespace IU4101ThreeSortStage
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 18000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

structure Params (M : Model.{u}) where
  P : RawPlan M
  B : M.obj
  z : M.obj
  i : M.obj
  j : M.obj
  p : M.obj
  O : M.obj
  r : N M
  s : N M
  table : Real M

def stage (L U T h f a : N M) := cp L (cp U (cp T (cp h (cp f a))))

def frontL (v : N M) := lo v
def frontU (v : N M) := lo (hi v)
def frontT (v : N M) := lo (hi (hi v))
def signedRow (v : N M) := lo (hi (hi (hi v)))
def scriptF (v : N M) := lo (hi (hi (hi (hi v))))
def scriptB (v : N M) := hi (hi (hi (hi (hi v))))

def midTarget (z i x : M.obj) (n : N M) :=
  if Valid z i x n then n else
    IU4101FirstSuccessorPlacement.candidate (IU4101FirstSuccessorPlacement.blankCode M) 0

theorem mid_target_valid (z i x : M.obj) (n : N M) : Valid z i x (midTarget z i x n) := by
  unfold midTarget
  split
  · assumption
  · exact IU4101FirstSuccessorPlacement.candidate_valid _ _ _ _ _

theorem mid_target_code {z i x : Γ → M.obj} (dz : V A z) (di : V A i) (dx : V A x)
    {n : Γ → N M} (dn : Num A n) : Num A (fun a => midTarget (z a) (i a) (x a) (n a)) :=
  Num.cond (key_distinct_code dn.hi.hi.lo (triple_word_code dz di dx dn.hi.hi)) dn (Num.const _)

theorem mid_target_complete {z i x o : M.obj} (h : Record z i x o) :
    ∃ n : N M, o = packedRecord z i x (midTarget z i x n) := by
  obtain ⟨n,hn,hx⟩ := every_record_is_packed h
  exact ⟨n,by simpa [midTarget,hn] using hx⟩

def image (e : Params M) (x : M.obj) (v : N M) :=
  render3 e.P.a e.z e.i e.j (Aligned e.p) x (residual e.P (scriptF v) (scriptB v))
    e.r e.s e.table (frontier (frontL v)) (frontier (frontU v)) (frontier (frontT v))

theorem frontier_code {v : Γ → N M} (dv : Num A v) :
    FnV A (fun t => frontier (v t)) :=
  dv.up.look (Num.norm (V.last A))

theorem image_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M} (dv : Num A v) :
    V A (fun t => image e (x t) (v t)) :=
  render3_code (V.const e.P.a) (V.const e.z) (V.const e.i) (V.const e.j) (V.const (Aligned e.p)) dx
    (residual_code e.P dv.hi.hi.hi.hi.lo dv.hi.hi.hi.hi.hi)
    (Num.const e.r) (Num.const e.s) (RV.const e.table)
    (frontier_code dv.lo) (frontier_code dv.hi.lo) (frontier_code dv.hi.hi.lo)

theorem image_raw (e : Params M) {x K : M.obj} (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (ia : M.mem e.i e.P.a) (ja : M.mem e.j e.P.a)
    (zv : IU4102.void e.z) (si : IU4102.succ e.z e.i) (sj : IU4102.succ e.i e.j) (v : N M) :
    M.mem (image e x v) e.P.X :=
  (render3_actual (x:=x) e.r e.s e.table (frontier_inside (frontL v)) (frontier_inside (frontU v))
    (frontier_inside (frontT v)) (aligned_raw raw).1 za ia ja zv si sj (residual_raw e.P _ _)).1

theorem row_code {B n x : Γ → M.obj} (dB : V A B) (dn : V A n) (dx : V A x) :
    IU823FO.D A (fun t => IU4102.row (B t) (n t) (x t)) := by
  apply IU823FO.D.congr (p:=fun t => ∃ U, M.atPair (B t) (n t) U ∧ M.mem (x t) U)
  · apply IU823FO.D.ex
    exact ((dn.up.ord (V.last A)).mem dB.up).and (dx.up.mem (V.last A))
  · intro t
    unfold IU4102.row
    exact exists_congr fun _ => and_congr_left' (val_iff _ _ _).symm

theorem stage_exact_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M} (dv : Num A v) :
    IU823FO.D A (fun t => Exact3 (Aligned e.p) e.z e.i e.j (x t) (image e (x t) (v t))
      e.r e.s e.table (frontL (v t)) (frontU (v t)) (frontT (v t))) := by
  let r := image_code e dx dv
  have loose := matches3_code (V.const (Aligned e.p)) (V.const e.z) (V.const e.i) (V.const e.j) dx
    (lower_of_code (V.const e.z) r) (r.rd (V.const e.i)) (r.rd (V.const e.j))
    (Num.const e.r) (Num.const e.s) (Num.const 0) (RV.const e.table) dv.lo dv.hi.lo dv.hi.hi.lo
  have pinned : IU823FO.D A (fun t => ∀ j : N M, j < lo (frontL (v t)) →
      read M (lowerOf e.z (image e (x t) (v t))) j.v = outputAt (Aligned e.p) e.z (x t) (look (frontL (v t)) j)) := by
    apply IU823FO.D.allN
    let j := Num.norm (V.last A)
    exact (j.lt dv.up.lo.lo).imp
      (((lower_of_code (V.const e.z) r.up).rd j.v).eq
        (output_at_code (V.const (Aligned e.p)) (V.const e.z) dx.up (dv.up.lo.look j)))
  exact (loose.and pinned).congr (fun _ => ⟨fun h =>
    ⟨⟨h.1.base.lower_diff,h.1.base.upper_diff,h.1.base.upper_valid,h.2,h.1.base.edge⟩,
       h.1.top_diff,h.1.top_valid,h.1.top_edge⟩,
    fun h => ⟨h.matches 0,h.base.lower_read⟩⟩)

def Legal (e : Params M) (x : M.obj) (v : N M) :=
  Exact3 (Aligned e.p) e.z e.i e.j x (image e x v) e.r e.s e.table (frontL v) (frontU v) (frontT v) ∧
    IU4102.row e.B (signedRow v).v (image e x v)

theorem legal_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v : Γ → N M} (dv : Num A v) :
    IU823FO.D A (fun t => Legal e (x t) (v t)) :=
  (stage_exact_code e dx dv).and (row_code (V.const e.B) dv.hi.hi.hi.lo.v (image_code e dx dv))

theorem secure_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {v n : Γ → N M}
    (dv : Num A v) (dn : Num A n) :
    IU823FO.D A (fun t => Secures (P:=e.P) e.B (image e (x t) (v t)) (HasPaths e.P) (n t) (signedRow (v t))) := by
  refine (row_code (V.const e.B) dv.hi.hi.hi.lo.v (image_code e dx dv)).and ?_
  apply IU823FO.D.all
  exact (row_code (V.const e.B) dv.up.hi.hi.hi.lo.v (V.last A)).imp
    (agree_code e.P (HasPaths e.P) (image_code e dx.up dv.up) (V.last A) dn.up)

def Transition (e : Params M) (x : M.obj) (n v w : N M) :=
  Legal e x w ∧ Initial (frontL v) (frontL w) ∧ Initial (frontU v) (frontU w) ∧ Initial (frontT v) (frontT w) ∧
    n ≤ lo (frontL w) ∧ n ≤ lo (frontU w) ∧ n ≤ lo (frontT w) ∧
    Occurs (outputAt (Aligned e.p) e.z x) (frontL w) n ∧
    Occurs (packedRecord e.z e.i x) (frontU w) (midTarget e.z e.i x n) ∧
    Occurs (packed2 e.z e.i e.j x) (frontT w) (topTarget e.z e.i e.j x n) ∧
    Secures (P:=e.P) e.B (image e x w) (HasPaths e.P) n (signedRow w) ∧
    ∀ y, IU4102.row e.B (signedRow w).v y →
      IU4102.row e.B (signedRow v).v y ∧ M.mem y (read M e.O n.v)

theorem transition_code (e : Params M) {x : Γ → M.obj} (dx : V A x) {n v w : Γ → N M}
    (dn : Num A n) (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun t => Transition e (x t) (n t) (v t) (w t)) := by
  have cL : IU823FO.D A (fun t => Occurs (outputAt (Aligned e.p) e.z (x t)) (frontL (w t)) (n t)) := by
    apply IU823FO.D.exN
    let k := Num.norm (V.last A)
    exact (k.lt dw.up.lo.lo).and
     ((output_at_code (V.const (Aligned e.p)) (V.const e.z) dx.up (dw.up.lo.look k)).eq
       (output_at_code (V.const (Aligned e.p)) (V.const e.z) dx.up dn.up))
  have cU : IU823FO.D A (fun t => Occurs (packedRecord e.z e.i (x t)) (frontU (w t))
      (midTarget e.z e.i (x t) (n t))) := by
    apply IU823FO.D.exN
    let k := Num.norm (V.last A)
    exact (k.lt dw.up.hi.lo.lo).and
      ((packed_record_code (V.const e.z) (V.const e.i) dx.up (dw.up.hi.lo.look k)).eq
        (packed_record_code (V.const e.z) (V.const e.i) dx.up
          (mid_target_code (V.const e.z) (V.const e.i) dx.up dn.up)))
  have cT : IU823FO.D A (fun t => Occurs (packed2 e.z e.i e.j (x t)) (frontT (w t))
      (topTarget e.z e.i e.j (x t) (n t))) := by
    apply IU823FO.D.exN
    let k := Num.norm (V.last A)
    exact (k.lt dw.up.hi.hi.lo.lo).and
      ((packed2_code (V.const e.z) (V.const e.i) (V.const e.j) dx.up (dw.up.hi.hi.lo.look k)).eq
        (packed2_code (V.const e.z) (V.const e.i) (V.const e.j) dx.up
          (top_target_code (V.const e.z) (V.const e.i) (V.const e.j) dx.up dn.up)))
  refine (legal_code e dx dw).and ((initial_code dv.lo dw.lo).and ((initial_code dv.hi.lo dw.hi.lo).and
    ((initial_code dv.hi.hi.lo dw.hi.hi.lo).and
    ((dn.le dw.lo.lo).and ((dn.le dw.hi.lo.lo).and ((dn.le dw.hi.hi.lo.lo).and
    (cL.and (cU.and (cT.and ((secure_code e dx dw dn).and ?_))))))))))
  apply IU823FO.D.all
  let y := V.last A
  exact (row_code (V.const e.B) dw.up.hi.hi.hi.lo.v y).imp
    ((row_code (V.const e.B) dv.up.hi.hi.hi.lo.v y).and (y.mem ((V.const e.O).rd dn.up.v)))

end IU4101ThreeSortStage
