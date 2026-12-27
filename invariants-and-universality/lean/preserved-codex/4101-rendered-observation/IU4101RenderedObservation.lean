import IU4101EdgeCircuit
import IU4101TwoSortRun

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101FiniteBasis IU4101SignedBasis IU4101TwoSortPhysical IU4101RectangleRows
open IU4101TwoSortCoverage IU4101TwoSortOpenStep IU4101TwoSortRun IU4101ResidualScript
open IU4101LookupPoolAlignment IU4101DualSuccessorPlacement IU4101FirstSuccessorRestriction
open IU4101BottomRecords IU4102.Native Classical
noncomputable section
namespace IU4101RenderedObservation
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 19000000
set_option maxRecDepth 9600
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Low (e : Params M) (i k n b : N M) :=
  readCoord e.P i.v e.z k.v n.v b.v ∧ IU823FO.bool b = b

def High (e : Params M) (i k n : N M) :=
  ∃ m, readCoord e.P i.v e.s k.v n.v m

def Other (e : Params M) (v i : N M) :=
  (¬ ∃ j k n m, readCoord e.P i.v j k n m) ∨
  ((∃ j k n m, readCoord e.P i.v j k n m ∧ j ≠ e.z ∧ j ≠ e.s) ∧
    IU4102.row e.P.O i.v (residual e.P (stageF v) (stageB v)))

def BottomBit (e : Params M) (v k n b : N M) :=
  bit (view M (outputAt (Aligned e.p) e.z e.x (look (stageL v) k))) n = IU823FO.bool b

def TopBit (e : Params M) (v k n : N M) :=
  bit e.table (edgeIndex e.z e.s e.x e.rank (look (stageL v) n) (look (stageU v) k)) = 1

def Positive (e : Params M) (v i : N M) :=
  Other e v i ∨ (∃ k n b : N M, Low e i k n b ∧ BottomBit e v k n b) ∨
    ∃ k n : N M, High e i k n ∧ TopBit e v k n

def Word (e : Params M) (v w : N M) :=
  ∀ j : N M, j < lo w → look w j ≠ 0 →
    let s := pred (look w j)
    if hi s = 0 then Positive e v (lo s) else ¬ Positive e v (lo s)

theorem coord_code (P : RawPlan M) {i j k n m : Γ → M.obj}
    (di : V A i) (dj : V A j) (dk : V A k) (dn : V A n) (dm : V A m) :
    IU823FO.D A (fun x => readCoord P (i x) (j x) (k x) (n x) (m x)) := by
  let s := fun t => match t with
    | 6 => i | 7 => j | 8 => k | 9 => n | 10 => m
    | 0 => fun _ => P.J | 1 => fun _ => P.S | 2 => fun _ => P.z
    | 3 => fun _ => P.u | 4 => fun _ => P.v | _ => fun _ => P.t
  have h (t : Nat) : V A (s t) := by
    rcases t with _|_|_|_|_|_|_|_|_|_|_|t <;>
      first | exact di | exact dj | exact dk | exact dn | exact dm | exact V.const _
  exact (IU4101RawCoordinates.of_formula (coordinateReadF 0 1 2 3 4 5 6 7 8 9 10) h).congr
    (fun x => coordinateReadS (fun t => s t x) 0 1 2 3 4 5 6 7 8 9 10)

theorem low_code (e : Params M) {i k n b : Γ → N M} (di : Num A i) (dk : Num A k)
    (dn : Num A n) (db : Num A b) :
    IU823FO.D A (fun x => Low e (i x) (k x) (n x) (b x)) :=
  (coord_code e.P di.v (V.const e.z) dk.v dn.v db.v).and (db.bool.eq db)

theorem high_code (e : Params M) {i k n : Γ → N M} (di : Num A i) (dk : Num A k)
    (dn : Num A n) : IU823FO.D A (fun x => High e (i x) (k x) (n x)) :=
  IU823FO.D.ex (coord_code e.P di.up.v (V.const e.s) dk.up.v dn.up.v (V.last A))

theorem original_row_code {B i x : Γ → M.obj} (dB : V A B) (di : V A i) (dx : V A x) :
    IU823FO.D A (fun t => IU4102.row (B t) (i t) (x t)) := by
  apply IU823FO.D.congr (p:=fun t => ∃ U, M.atPair (B t) (i t) U ∧ M.mem (x t) U)
  · apply IU823FO.D.ex
    exact ((di.up.ord (V.last A)).mem dB.up).and (dx.up.mem (V.last A))
  · intro t
    unfold IU4102.row
    exact exists_congr fun _ => and_congr_left' (val_iff _ _ _).symm

theorem other_code (e : Params M) {v i : Γ → N M} (dv : Num A v) (di : Num A i) :
    IU823FO.D A (fun x => Other e (v x) (i x)) := by
  let A₂ := A.up.up
  let A₃ := A₂.up
  let j := (V.last A).up.up.up
  let c := coord_code e.P di.up.up.up.up.v j (V.last A.up).up.up
    (V.last A₂).up (V.last A₃)
  have u : IU823FO.D A (fun x => ∃ j k n m, readCoord e.P (i x).v j k n m) := IU823FO.D.ex (IU823FO.D.ex (IU823FO.D.ex (IU823FO.D.ex c)))
  have t : IU823FO.D A (fun x => ∃ j k n m, readCoord e.P (i x).v j k n m ∧ j ≠ e.z ∧ j ≠ e.s) := IU823FO.D.ex (IU823FO.D.ex (IU823FO.D.ex (IU823FO.D.ex
    (c.and ((j.eq (V.const e.z)).neg.and (j.eq (V.const e.s)).neg)))))
  exact u.neg.or (t.and (original_row_code (V.const e.P.O) di.v
    (residual_code e.P dv.hi.hi.hi.lo dv.hi.hi.hi.hi)))

private theorem zero_numeric (P : RawPlan M) {q z k n m : M.obj} (qX : M.mem q P.X)
    (zv : IU4102.void z) (e : RawTest q z k n m) : M.mem k M.omega ∧ M.mem n M.omega := by
  have r := (P.raw q).mp qX
  obtain ⟨f,b,v,v',rr⟩ := e
  have d := r.base z f v zv
  have v'' := (rawTestDigit r v d v' (.inl zv)).mp ⟨f,b,v,v',rr⟩
  exact ⟨(IU4103.typed d v').1,(IU4103.typed (IU4103.typed d v').2 v'').1⟩

private theorem succ_numeric (P : RawPlan M) {q z s k n m : M.obj} (qX : M.mem q P.X)
    (one : IU4102.succ z s) (e : RawTest q s k n m) : M.mem k M.omega ∧ M.mem n M.omega := by
  have r := (P.raw q).mp qX
  obtain ⟨f,b,v,v',rr⟩ := e
  have d := r.successor s z f v one
  exact ⟨(IU4103.typed d v').1,(IU4103.typed d v').2 n
    ((rawTestBit r v v' one).mp ⟨f,b,v,v',rr⟩)⟩

private theorem raw_transfer (P : RawPlan M) {q y i k n m : M.obj}
    (qX : M.mem q P.X) (yX : M.mem y P.X)
    (e : M.mem i P.a → read M y i = read M q i) :
    RawTest y i k n m ↔ RawTest q i k n m := by
  have qg := ((P.raw q).mp qX).family
  have yg := ((P.raw y).mp yX).family
  have eq (f : M.obj) : IU4102.val y i f ↔ IU4102.val q i f := by
    constructor
    · intro v
      have ia := (IU4103.typed yg v).1
      exact ((read_old yg v).symm.trans (e ia)).symm ▸ legal_read_old qg ia
    · intro v
      have ia := (IU4103.typed qg v).1
      exact ((read_old qg v).symm.trans (e ia).symm).symm ▸ legal_read_old yg ia
  unfold RawTest
  exact exists_congr fun f => exists_congr fun b => and_congr (eq f) Iff.rfl

theorem positive_exact (e : Params M) {K : M.obj} (raw : IU311Internal.Raw M e.p K)
    (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a) (zv : IU4102.void e.z)
    (one : IU4102.succ e.z e.s) (v i : N M) :
    Positive e v i ↔ IU4102.row e.P.O i.v (image e v) := by
  let q := residual e.P (stageF v) (stageB v)
  let y := image e v
  have qX : M.mem q e.P.X := residual_raw e.P _ _
  obtain ⟨yX,lower,upper,other⟩ := render_actual (x:=e.x) e.rank e.table
    (frontier_inside (stageL v)) (frontier_inside (stageU v)) (aligned_raw raw).1 za sa zv one qX
  change M.mem y e.P.X at yX
  change ∀ j : N M, (IU4101ProductRows.zeroEncode (read M (read M y e.z) j.v)).v =
    outputAt (Aligned e.p) e.z e.x (look (stageL v) j) at lower
  have l (k n : N M) (m : M.obj) : RawTest y e.z k.v n.v m ↔
      m = (bit (view M (outputAt (Aligned e.p) e.z e.x (look (stageL v) k))) n).v := by
    rw [rankzero_test e.P za zv yX k n m, lower_of_read, lower k]
  have u (k n : N M) (m : M.obj) : RawTest y e.s k.v n.v m ↔ TopBit e v k n :=
    (rankone_test e.P sa one yX k n m).trans
      ((rankone_test e.P sa one yX k n (0 : N M).v).symm.trans (upper k n))
  have o {j k n m : M.obj} (co : readCoord e.P i.v j k n m) (jz : j ≠ e.z) (js : j ≠ e.s) :
      IU4102.row e.P.O i.v y ↔ IU4102.row e.P.O i.v q := by
    rw [oldRow_test e.P co,oldRow_test e.P co,and_iff_right yX,and_iff_right qX]
    exact raw_transfer e.P qX yX (fun a => other j a jz js)
  constructor
  · rintro ((no|⟨⟨j,k,n,m,c,jz,js⟩,row⟩)|⟨k,n,b,⟨c,bb⟩,p⟩|⟨k,n,⟨m,c⟩,p⟩)
    · exact (oldRow_blank e.P i no y).mpr yX
    · exact (o c jz js).mpr row
    · apply (oldRow_test e.P c y).mpr
      refine ⟨yX,(l k n b.v).mpr ?_⟩
      exact congrArg N.v (bb.symm.trans p.symm)
    · exact (oldRow_test e.P c y).mpr ⟨yX,(u k n m).mpr p⟩
  · intro row
    by_cases co : ∃ j k n m, readCoord e.P i.v j k n m
    · obtain ⟨j,k,n,m,c⟩ := co
      have test := ((oldRow_test e.P c y).mp row).2
      by_cases jz : j = e.z
      · subst j
        obtain ⟨kt,nt⟩ := zero_numeric e.P yX zv test
        let k' : N M := ⟨k,kt⟩
        let n' : N M := ⟨n,nt⟩
        let b := bit (view M (outputAt (Aligned e.p) e.z e.x (look (stageL v) k'))) n'
        have eq : m = b.v := (l k' n' m).mp test
        have bb : IU823FO.bool b = b := bit_bool _ _
        refine .inr (.inl ⟨k',n',b,⟨?_,bb⟩,bb.symm⟩)
        exact eq ▸ c
      · by_cases js : j = e.s
        · subst j
          obtain ⟨kt,nt⟩ := succ_numeric e.P yX one test
          let k' : N M := ⟨k,kt⟩
          let n' : N M := ⟨n,nt⟩
          exact .inr (.inr ⟨k',n',⟨m,c⟩,(u k' n' m).mp test⟩)
        · exact .inl (.inr ⟨⟨j,k,n,m,c,jz,js⟩,(o c jz js).mp row⟩)
    · exact .inl (.inl co)

theorem word_exact (e : Params M) {C K : M.obj} (basis : Refined e.P C e.B)
    (raw : IU311Internal.Raw M e.p K) (za : M.mem e.z e.P.a) (sa : M.mem e.s e.P.a)
    (zv : IU4102.void e.z) (one : IU4102.succ e.z e.s) (v w : N M) :
    Word e v w ↔ IU4102.row e.B w.v (image e v) := by
  have yX := image_raw e raw za sa zv one v
  rw [basis.rows,and_iff_right yX]
  unfold Word AllTests Test
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  rw [basis.signed_rows,and_iff_right yX]
  unfold signed
  dsimp only
  split <;> simp only [positive_exact e raw za sa zv one]

end IU4101RenderedObservation
