import IU4101TwoSortCoverage
import IU4101TwoSortSemantics

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101FiniteBasis IU4101RawPayload IU4101BottomRecords IU4101FirstSuccessorRecords
open IU4101FirstSuccessorRestriction IU4101FirstSuccessorPlacement IU4101TwoSortPhysical IU4101TwoSortStage
open IU4101RectangleRows IU4101RectangleGuard IU4101TwoSortOpenStep IU4101ResidualScript IU4101TwoSortCoverage
open IU4101InternalEnumeration IU4101LookupPoolAlignment IU4101DualSuccessorPlacement IU4102.Native Classical
noncomputable section
namespace IU4101TwoSortRun
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 22000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

structure Params (M : Model.{u}) where
  P : RawPlan M
  B : M.obj
  z : M.obj
  s : M.obj
  p : M.obj
  x : M.obj
  U : M.obj
  rank : N M
  table : Real M

def stage (L U h f a : N M) := cp L (cp U (cp h (cp f a)))

def stageL (v : N M) := lo v
def stageU (v : N M) := lo (hi v)
def stageRow (v : N M) := lo (hi (hi v))
def stageF (v : N M) := lo (hi (hi (hi v)))
def stageB (v : N M) := hi (hi (hi (hi v)))

def image (e : Params M) (v : N M) :=
  render e.P.a e.z e.s (Aligned e.p) e.x (residual e.P (stageF v) (stageB v))
    e.rank e.table (frontier (stageL v)) (frontier (stageU v))

theorem frontier_code {v : Γ → N M} (dv : Num A v) :
    FnV A (fun t => frontier (v t)) :=
  dv.up.look (Num.norm (V.last A))

theorem image_code (e : Params M) {v : Γ → N M} (dv : Num A v) :
    V A (fun t => image e (v t)) :=
  render_code (V.const e.P.a) (V.const e.z) (V.const e.s) (V.const (Aligned e.p)) (V.const e.x)
    (residual_code e.P dv.hi.hi.hi.lo dv.hi.hi.hi.hi) (Num.const e.rank) (RV.const e.table)
    (frontier_code dv.lo) (frontier_code dv.hi.lo)

theorem image_raw (e : Params M) {K : M.obj} (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) (v : N M) :
    M.mem (image e v) e.P.X :=
  (render_actual (x:=e.x) e.rank e.table (frontier_inside (stageL v)) (frontier_inside (stageU v))
    (aligned_raw raw).1 za sa zv one (residual_raw e.P _ _)).1

private theorem row_code {B n x : Γ → M.obj} (dB : V A B) (dn : V A n) (dx : V A x) :
    IU823FO.D A (fun t => IU4102.row (B t) (n t) (x t)) := by
  apply IU823FO.D.congr (p:=fun t => ∃ U, M.atPair (B t) (n t) U ∧ M.mem (x t) U)
  · apply IU823FO.D.ex
    exact ((dn.up.ord (V.last A)).mem dB.up).and (dx.up.mem (V.last A))
  · intro t
    unfold IU4102.row
    exact exists_congr fun _ => and_congr_left' (val_iff _ _ _).symm

private theorem stage_exact_code (e : Params M) {v : Γ → N M} (dv : Num A v) :
    IU823FO.D A (fun t => Exact (Aligned e.p) e.z e.s e.x (image e (v t))
      e.rank e.table (stageL (v t)) (stageU (v t))) := by
  let r := image_code e dv
  have loose := matches_code (V.const (Aligned e.p)) (V.const e.z)
    (V.const e.s) (V.const e.x) (lower_of_code (V.const e.z) r)
    (r.rd (V.const e.s)) (Num.const e.rank) (Num.const 0) (RV.const e.table) dv.lo dv.hi.lo
  have pinned : IU823FO.D A (fun t => ∀ j : N M, j < lo (stageL (v t)) →
      read M (lowerOf e.z (image e (v t))) j.v = outputAt (Aligned e.p) e.z e.x (look (stageL (v t)) j)) := by
    apply IU823FO.D.allN
    let j := Num.norm (V.last A)
    exact (j.lt dv.up.lo.lo).imp
      (((lower_of_code (V.const e.z) r.up).rd j.v).eq
        (output_at_code (V.const (Aligned e.p)) (V.const e.z) (V.const e.x) (dv.up.lo.look j)))
  exact (loose.and pinned).congr (fun _ => ⟨fun h =>
    ⟨h.1.lower_diff,h.1.upper_diff,h.1.upper_valid,h.2,h.1.edge⟩,
    fun h => ⟨h.matches 0,h.lower_read⟩⟩)

def Legal (e : Params M) (v : N M) :=
  Exact (Aligned e.p) e.z e.s e.x (image e v) e.rank e.table (stageL v) (stageU v) ∧
    IU4102.row e.B (stageRow v).v (image e v)

theorem legal_code (e : Params M) {v : Γ → N M} (dv : Num A v) :
    IU823FO.D A (fun t => Legal e (v t)) :=
  (stage_exact_code e dv).and (row_code (V.const e.B) dv.hi.hi.lo.v (image_code e dv))

private theorem lower_occurs_code (e : Params M) {L j : Γ → N M}
    (dl : Num A L) (dj : Num A j) :
    IU823FO.D A (fun t => Occurs (outputAt (Aligned e.p) e.z e.x) (L t) (j t)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.lt dl.up.lo).and
    ((output_at_code (V.const (Aligned e.p)) (V.const e.z) (V.const e.x) (dl.up.look k)).eq
      (output_at_code (V.const (Aligned e.p)) (V.const e.z) (V.const e.x) dj.up))

private theorem upper_occurs_code (e : Params M) {U j : Γ → N M}
    (du : Num A U) (dj : Num A j) :
    IU823FO.D A (fun t => Occurs (packedRecord e.z e.s e.x) (U t) (j t)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.lt du.up.lo).and
    ((packed_record_code (V.const e.z) (V.const e.s) (V.const e.x) (du.up.look k)).eq
      (packed_record_code (V.const e.z) (V.const e.s) (V.const e.x) dj.up))

private theorem secure_code (e : Params M) {v i : Γ → N M} (dv : Num A v) (di : Num A i) :
    IU823FO.D A (fun t => Secures (P:=e.P) e.B (image e (v t)) (HasPaths e.P) (i t) (stageRow (v t))) := by
  refine (row_code (V.const e.B) dv.hi.hi.lo.v (image_code e dv)).and ?_
  apply IU823FO.D.all
  exact (row_code (V.const e.B) dv.up.hi.hi.lo.v (V.last A)).imp
    (agree_code e.P (HasPaths e.P) (image_code e dv.up) (V.last A) di.up)

def Transition (e : Params M) (target : Fn M) (n v w : N M) :=
  Legal e w ∧ Initial (stageL v) (stageL w) ∧ Initial (stageU v) (stageU w) ∧
    n ≤ lo (stageL w) ∧ n ≤ lo (stageU w) ∧
    Occurs (outputAt (Aligned e.p) e.z e.x) (stageL w) n ∧
    Occurs (packedRecord e.z e.s e.x) (stageU w) (target n) ∧
    Secures (P:=e.P) e.B (image e w) (HasPaths e.P) n (stageRow w) ∧
    ∀ y, IU4102.row e.B (stageRow w).v y →
      IU4102.row e.B (stageRow v).v y ∧ M.mem y (read M e.U n.v)

theorem transition_code (e : Params M) {tar : Γ → Fn M} {n v w : Γ → N M}
    (dt : FnV A tar) (dn : Num A n) (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun t => Transition e (tar t) (n t) (v t) (w t)) := by
  refine (legal_code e dw).and ((initial_code dv.lo dw.lo).and
    ((initial_code dv.hi.lo dw.hi.lo).and ((dn.le dw.lo.lo).and ((dn.le dw.hi.lo.lo).and
      ((lower_occurs_code e dw.lo dn).and ((upper_occurs_code e dw.hi.lo (dt.call dn)).and
        ((secure_code e dw dn).and ?_)))))))
  apply IU823FO.D.all
  let y := V.last A
  exact (row_code (V.const e.B) dw.up.hi.hi.lo.v y).imp
    ((row_code (V.const e.B) dv.up.hi.hi.lo.v y).and (y.mem ((V.const e.U).rd dn.up.v)))

theorem stage_exists (e : Params M) {C G c D Q K : M.obj}
    (basis : Refined e.P C e.B) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.U Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (up : UpperArm e.table) (dn : LowerArm e.table) (target : Fn M)
    (valid : ∀ j : N M, Valid e.z e.s e.x (target j))
    (n v : N M) (start : Legal e v) :
    ∃ w, Transition e target n v w := by
  obtain ⟨l,u,h,f,b,il,iu,hx,ex,lb,ub,cl,cu,sec,cert⟩ :=
    next_joint_stage e.P basis za sa zv one chart dense bank sections raw
      (image_raw e raw za sa zv one v) hL e.rank (stageRow v) n n e.table up dn
        start.1 start.2 n (target n) (valid n)
  let w := stage l u h f b
  have eL : stageL w = l := lo_cp _ _
  have eU : stageU w = u := by simp [stageU,w,stage]
  have eh : stageRow w = h := by simp [stageRow,w,stage]
  have ef : stageF w = f := by simp [stageF,w,stage]
  have eb : stageB w = b := by simp [stageB,w,stage]
  have ey : image e w = render e.P.a e.z e.s (Aligned e.p) e.x
      (residual e.P f b) e.rank e.table (frontier l) (frontier u) := by
    unfold image
    rw [eL,eU,ef,eb]
  refine ⟨w,?_⟩
  unfold Transition Legal
  rw [eL,eU,eh,ey]
  exact ⟨⟨ex,sec.1⟩,il,iu,lb,ub,cl,cu,sec,cert⟩

def leastStage (e : Params M) (target : Fn M) (n v : N M) :=
  pick 0 (TraceP.Least (Transition e target n v))

theorem least_stage_code (e : Params M) {tar : Γ → Fn M} {n v : Γ → N M}
    (dt : FnV A tar) (dn : Num A n) (dv : Num A v) :
    Num A (fun t => leastStage e (tar t) (n t) (v t)) := by
  unfold leastStage TraceP.Least
  apply Num.pick
  let w := Num.norm (V.last A)
  apply IU823FO.D.and (transition_code e dt.up dn.up dv.up w)
  apply IU823FO.D.allN
  let k := Num.norm (V.last A.up)
  exact (k.lt w.up).imp (transition_code e dt.up.up dn.up.up dv.up.up k).neg

theorem least_stage_actual (e : Params M) {tar : Fn M} (ht : Inside tar) {n v : N M}
    (hex : ∃ w, Transition e tar n v w) :
    Transition e tar n v (leastStage e tar n v) := by
  obtain ⟨w,c⟩ := TraceP.least_exists
    (transition_code e (FnV.fixed ht) (Num.const n) (Num.const v) (Num.norm (V.root M))) hex
  have eq : leastStage e tar n v = w :=
    pick_spec c (fun _ b => anti (TraceP.Least.le b c.1) (TraceP.Least.le c b.1))
  exact eq.symm ▸ c.1

def run (e : Params M) (tar : Fn M) (v : N M) :=
  iter v (leastStage e tar)

theorem run_inside (e : Params M) {tar : Fn M} (ht : Inside tar) (v : N M) :
    Inside (run e tar v) := by
  apply graph_exists
  exact Num.iter (s:=fun _ => leastStage e tar) (Num.const v) (Num.norm (V.root M))
    (least_stage_code e (FnV.fixed ht)
      (Num.norm (V.last (base M))).up (Num.norm (V.last (base M).up)))

/-- Genuine internal model-natural sequence of all chosen finite stages.
    An available initial stage and a true enumerable upper roster suffice;
    no oracle giving the next witness, external dependent choice or Borel
    selection theorem is used to obtain the internal run. -/
theorem run_actual (e : Params M) {tar : Fn M} (ht : Inside tar) {v : N M}
    (start : Legal e v) (exists_step : ∀ n w : N M, Legal e w → ∃ r, Transition e tar n w r) :
    (∀ n, Legal e (run e tar v n)) ∧
      ∀ n : N M, Transition e tar n (run e tar v n) (run e tar v (S n)) := by
  have step : Step (leastStage e tar) := fun n w => least_stage_code e (FnV.fixed ht) n w
  have good (n : N M) : Legal e (run e tar v n) := by
    apply IU823FO.D.ind (r:=fun n => Legal e (run e tar v n)) _ _ _ n
    · exact legal_code e ((FnV.fixed (run_inside e ht v)).call (Num.norm (V.root M)))
    · unfold run
      rwa [iter_zero _ step]
    · intro n hn
      change Legal e (iter v (leastStage e tar) (S n))
      rw [iter_succ _ step]
      exact (least_stage_actual e ht (exists_step n _ hn)).1
  refine ⟨good,fun n => ?_⟩
  unfold run
  rw [iter_succ _ step]
  exact least_stage_actual e ht (exists_step n _ (good n))

def canonicalTarget (e : Params M) : Fn M := enum (FirstIndices e.z e.s e.x)

theorem canonical_inside (e : Params M) : Inside (canonicalTarget e) := enum_inside _

theorem canonical_valid (e : Params M) (j : N M) : Valid e.z e.s e.x (canonicalTarget e j) :=
  IU4101TwoSortSemantics.packed_of_valid_first_index _ _ _
    (enum_mem (first_indices_unbounded e.z e.s e.x) j)

theorem canonical_complete (e : Params M) :
    IU4101TwoSortSemantics.UpperComplete e.z e.s e.x (canonicalTarget e) :=
  IU4101TwoSortSemantics.canonical_upper_complete _ _ _

/-- Install the initial genuine raw neighborhood from the actual empty
    two frontiers and then iterate the exact least numerical operation
    on the actual canonical upper roster. No feasibility/recursion
    predicate is supplied by the caller. -/
theorem actual_canonical_run (e : Params M) {C G c D Q K : M.obj}
    (basis : Refined e.P C e.B) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s)
    (chart : Chart e.P.X e.B G c) (dense : DenseChart G)
    (bank : RowBank e.P e.B e.z G c D e.U Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned e.p))
    (raw : IU311Internal.Raw M e.p K) (hL : HasPaths e.P → Unbounded e.P.L)
    (up : UpperArm e.table) (dn : LowerArm e.table)
    (q : M.obj) (qx : M.mem q e.P.X) (w : N M) (qw : IU4102.row e.B w.v q) :
    ∃ v : N M, Legal e v ∧ (∀ r, IU4102.row e.B (stageRow v).v r → IU4102.row e.B w.v r) ∧
      Inside (run e (canonicalTarget e) v) ∧
      (∀ n, Legal e (run e (canonicalTarget e) v n)) ∧
      ∀ n : N M, Transition e (canonicalTarget e) n
        (run e (canonicalTarget e) v n) (run e (canonicalTarget e) v (S n)) := by
  let blank := blankCode M
  have el : lo blank = 0 := lo_tab _ _
  have no (j : N M) (h : j < lo blank) : False := lt0 j (el ▸ h)
  have old : Exact (Aligned e.p) e.z e.s e.x q e.rank e.table blank blank :=
    ⟨fun j _ h _ _ => (no j h).elim,fun j _ h _ _ => (no j h).elim,
      fun j h => (no j h).elim,fun j h => (no j h).elim,fun j _ h _ => (no j h).elim⟩
  obtain ⟨l,u,h,f,b,_,_,_,hit,ns,cert⟩ :=
    next_numeric_open e.P basis za sa zv one chart dense bank sections raw qx (HasPaths e.P)
      (fun a => a) hL e.rank w 0 e.table up dn old qw
  let v := stage l u h f b
  have eL : stageL v = l := lo_cp _ _
  have eU : stageU v = u := by simp [stageU,v,stage]
  have eh : stageRow v = h := by simp [stageRow,v,stage]
  have ey : image e v = render e.P.a e.z e.s (Aligned e.p) e.x
      (residual e.P f b) e.rank e.table (frontier l) (frontier u) := by
    unfold image
    rw [eL,eU,show stageF v = f by simp [stageF,v,stage],show stageB v = b by simp [stageB,v,stage]]
  have legal : Legal e v := by
    unfold Legal
    rw [eL,eU,eh,ey]
    exact ⟨hit,ns⟩
  obtain ⟨status,steps⟩ := run_actual e (canonical_inside e) legal
    (stage_exists e basis za sa zv one chart dense bank sections raw hL up dn _ (canonical_valid e))
  exact ⟨v,legal,fun r h => (cert r (eh ▸ h)).1,run_inside e (canonical_inside e) v,status,steps⟩

end IU4101TwoSortRun
