import IU4101RenderedObservation
import IU4101TwoSortFamily

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101FiniteBasis IU4101TwoSortPhysical IU4101TwoSortRun IU4101RectangleRows
open IU4101TwoSortStage IU4101TwoSortCoverage IU4101TwoSortOpenStep IU4101ResidualScript IU4101TwoSortFamily
open IU4101LookupPoolAlignment IU4101FirstSuccessorRestriction IU4101FirstSuccessorRecords
open IU4101BottomRecords IU4101RenderedObservation IU4102.Native Classical
noncomputable section
namespace IU4101TwoSortStageNormal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 19000000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Clean (e : Params M) (v : N M) :=
  Distinct (outputAt (Aligned e.p) e.z e.x) (stageL v) ∧
  Distinct (packedRecord e.z e.s e.x) (stageU v) ∧
  ∀ j : N M, j < lo (stageU v) → Valid e.z e.s e.x (look (stageU v) j)

private theorem one_equiv_bit (A : M.obj) (j k : N M) (t : Real M) (i : N M)
    (h : requestBit A j k = 1 ↔ bit t i = 1) : requestBit A j k = bit t i := by
  unfold requestBit bit at *
  by_cases a : M.mem k.v (read M A j.v) <;> by_cases b : M.mem i.v t.v
  · simp [a,b]
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b]

theorem legal_iff (e : Params M) {K : M.obj} (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z)
    (one : IU4102.succ e.z e.s) (v : N M) :
    Legal e v ↔ Clean e v ∧ IU4102.row e.B (stageRow v).v (image e v) := by
  let y := image e v
  obtain ⟨yX,bb,sb,_⟩ := render_actual (x:=e.x) e.rank e.table
    (frontier_inside (stageL v)) (frontier_inside (stageU v)) (aligned_raw raw).1
      za sa zv one (residual_raw e.P (stageF v) (stageB v))
  change M.mem y e.P.X at yX
  refine ⟨fun x => ⟨⟨x.1.lower_diff,x.1.upper_diff,x.1.upper_valid⟩,x.2⟩,
    fun ⟨⟨l,u,k⟩,row⟩ => ⟨⟨l,u,k,fun j _ => ?_,fun j k _ _ => ?_⟩,row⟩⟩
  · rw [lower_of_read]
    exact bb j
  · symm
    apply one_equiv_bit
    exact (rankone_test e.P sa one yX j k (0 : N M).v).symm.trans (sb j k)

/-- A purely fixed property of the old original row. The arbitrary
    candidate input disappears because both points are in that same row. -/
def Uniform (e : Params M) (n h : N M) :=
  ∀ a b, IU4102.row e.B h.v a → IU4102.row e.B h.v b → Agree e.P (HasPaths e.P) a b n

def Included (e : Params M) (v w : N M) :=
  ∀ a, IU4102.row e.B v.v a → IU4102.row e.B w.v a

def IncludedOpen (e : Params M) (n v w : N M) :=
  ∀ a, IU4102.row e.B (stageRow w).v a →
    IU4102.row e.B (stageRow v).v a ∧ M.mem a (read M e.U n.v)

def FixedStep (e : Params M) (n v w : N M) :=
  Initial (stageL v) (stageL w) ∧ Initial (stageU v) (stageU w) ∧
  n ≤ lo (stageL w) ∧ n ≤ lo (stageU w) ∧
  Uniform e n (stageRow w) ∧ IncludedOpen e n v w

theorem uniform_iff (e : Params M) (n v : N M)
    (h : IU4102.row e.B (stageRow v).v (image e v)) :
    Secures (P:=e.P) e.B (image e v) (HasPaths e.P) n (stageRow v) ↔
    Uniform e n (stageRow v) := by
  refine ⟨fun s a b ra rb => ⟨?_,?_⟩,fun u => ⟨h,fun a ha => u _ _ h ha⟩⟩
  · intro path j jh
    exact ((s.2 a ra).1 path j jh).symm.trans ((s.2 b rb).1 path j jh)
  · intro j jh
    exact ((s.2 a ra).2 j jh).symm.trans ((s.2 b rb).2 j jh)

theorem transition_iff (e : Params M) (tar : Fn M) (n v w : N M) :
    Transition e tar n v w ↔ Legal e w ∧ FixedStep e n v w ∧
      Occurs (outputAt (Aligned e.p) e.z e.x) (stageL w) n ∧
      Occurs (packedRecord e.z e.s e.x) (stageU w) (tar n) := by
  constructor
  · rintro ⟨h,il,iu,ll,lu,ol,ou,s,prev⟩
    exact ⟨h,⟨il,iu,ll,lu,(uniform_iff e n w h.2).mp s,prev⟩,ol,ou⟩
  · rintro ⟨h,⟨il,iu,ll,lu,s,prev⟩,ol,ou⟩
    exact ⟨h,il,iu,ll,lu,ol,ou,(uniform_iff e n w h.2).mpr s,prev⟩

theorem initial_iff (e : Params M) (w v : N M) :
    InitialSafe e w v ↔ Legal e v ∧ Included e (stageRow v) w := Iff.rfl

theorem uniform_code (e : Params M) {n h : Γ → N M} (dn : Num A n) (dh : Num A h) :
    IU823FO.D A (fun x => Uniform e (n x) (h x)) := by
  apply IU823FO.D.all
  apply IU823FO.D.all
  let a := (V.last A).up
  let b := V.last A.up
  exact (original_row_code (V.const e.B) dh.up.up.v a).imp
    ((original_row_code (V.const e.B) dh.up.up.v b).imp (agree_code e.P (HasPaths e.P) a b dn.up.up))

theorem included_code (e : Params M) {v w : Γ → N M} (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun x => Included e (v x) (w x)) := by
  apply IU823FO.D.all
  let y := V.last A
  exact (original_row_code (V.const e.B) dv.up.v y).imp
    (original_row_code (V.const e.B) dw.up.v y)

theorem include_open_code (e : Params M) {n v w : Γ → N M}
    (dn : Num A n) (dv : Num A v) (dw : Num A w) :
    IU823FO.D A (fun x => IncludedOpen e (n x) (v x) (w x)) := by
  apply IU823FO.D.all
  let y := V.last A
  exact (original_row_code (V.const e.B) dw.up.hi.hi.lo.v y).imp
    ((original_row_code (V.const e.B) dv.up.hi.hi.lo.v y).and (y.mem ((V.const e.U).rd dn.up.v)))

theorem fixed_step_code (e : Params M) {n v w : Γ → N M} (dn : Num A n) (dv : Num A v)
    (dw : Num A w) : IU823FO.D A (fun x => FixedStep e (n x) (v x) (w x)) :=
  (initial_code dv.lo dw.lo).and ((initial_code dv.hi.lo dw.hi.lo).and
    ((dn.le dw.lo.lo).and ((dn.le dw.hi.lo.lo).and ((uniform_code e dn dw.hi.hi.lo).and
      (include_open_code e dn dv dw)))))

end IU4101TwoSortStageNormal
