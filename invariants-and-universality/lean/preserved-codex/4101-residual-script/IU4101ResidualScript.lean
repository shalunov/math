import IU4101TwoSortOpenStep

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101FiniteBasis IU4101SignedBasis IU4101RawPayload IU4101BottomBoard IU4101InternalEnumeration
open IU4101TwoSortPhysical IU4101RectangleRows IU4101RectangleGuard IU4101TwoSortOpenStep
open IU4101TwoSortStage IU4101DualSuccessorPlacement IU4101LookupPoolAlignment
open IU4102.Native Classical
noncomputable section
namespace IU4101ResidualScript
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 15500000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def pad (w j : N M) :=
  if j < lo w then look w j else 0

theorem pad_code {w : Γ → N M} (dw : Num A w) :
    FnV A (fun t j => pad (w t) j) := by
  let j := Num.norm (V.last A)
  exact Num.cond (j.lt dw.up.lo) (dw.up.look j) (Num.const 0)

theorem pad_inside (w : N M) : Inside (pad w) :=
  graph_exists (Num.cond ((Num.norm (V.root M)).lt (Num.const (lo w)))
    ((Num.const w).look (Num.norm (V.root M))) (Num.const 0))

def residual (P : RawPlan M) (f b : N M) :=
  rebuild P.a P.I P.B P.L (graphOf (pad f)) (tape (pad b))

theorem residual_code (P : RawPlan M) {f b : Γ → N M} (df : Num A f) (db : Num A b) :
    V A (fun t => residual P (f t) (b t)) :=
  rebuild_code (V.const P.a) (V.const P.I) (V.const P.B) (V.const P.L)
    (pad_code df).graph (pad_code db).tape

theorem residual_raw (P : RawPlan M) (a b : N M) : M.mem (residual P a b) P.X :=
  (P.raw _).mpr (rebuilt_maps _ _ _ _ _ _)

def natScript (P : RawPlan M) (q : M.obj) (n : N M) := tab n (naturalPayload q P.I P.L)

def bitScript (P : RawPlan M) (q : M.obj) (n : N M) := tab n (bit (binaryPayload q P.I P.B))

theorem nat_script_code (P : RawPlan M) {q : Γ → M.obj} {n : Γ → N M}
    (dq : V A q) (dn : Num A n) : Num A (fun t => natScript P (q t) (n t)) :=
  dn.tab (natural_payload_code dq (V.const P.I) (V.const P.L))

theorem bit_script_code (P : RawPlan M) {q : Γ → M.obj} {n : Γ → N M}
    (dq : V A q) (dn : Num A n) : Num A (fun t => bitScript P (q t) (n t)) :=
  dn.tab (binary_payload_code dq (V.const P.I) (V.const P.B)).bit

theorem residual_agrees (P : RawPlan M) (mixed : Prop) (hL : mixed → Unbounded P.L)
    (q : M.obj) (n : N M) :
    Agree P mixed q (residual P (natScript P q n) (bitScript P q n)) n := by
  constructor
  · intro m i ih
    unfold residual
    rw [rebuilt_natural _ P.index P.one (hL m) (fun j => (P.classes j).2),
      IU823FO.Inside.graph (pad_inside _)|>.fun_eq, pad, natScript,lo_tab,ite_eq_left ih,
      look_tab (natural_payload_inside q P.I P.L) ih]
  · intro i ih
    unfold residual
    rw [rebuilt_binary _ P.index P.one P.bi (fun j => (P.classes j).1),
      (pad_inside _).bit_tape,pad,bitScript,lo_tab,ite_eq_left ih,
      look_tab (bitIn (binaryPayload q P.I P.B)) ih,bit_bool]

private theorem test_of_read (P : RawPlan M) {q y i k n m : M.obj}
    (qX : M.mem q P.X) (yX : M.mem y P.X)
    (e : M.mem i P.a → read M q i = read M y i) :
    RawTest q i k n m ↔ RawTest y i k n m := by
  have qg := ((P.raw q).mp qX).family
  have yg := ((P.raw y).mp yX).family
  have eq (f : M.obj) : IU4102.val q i f ↔ IU4102.val y i f := by
    constructor
    · intro v
      have ia := (IU4103.typed qg v).1
      exact ((read_old qg v).symm.trans (e ia)).symm ▸ legal_read_old yg ia
    · intro v
      have ia := (IU4103.typed yg v).1
      exact ((read_old yg v).symm.trans (e ia).symm).symm ▸ legal_read_old qg ia
  unfold RawTest
  exact exists_congr fun f => exists_congr fun b' => and_congr (eq f) Iff.rfl

def stageBound (P : RawPlan M) (mixed : Prop) (w : N M) :=
  S (hi (tab (lo w) (fun i => bound P mixed (lo (pred (look w i))))))

theorem stage_bound_code (P : RawPlan M) (mixed : Prop) {w : Γ → N M} (dw : Num A w) :
    Num A (fun t => stageBound P mixed (w t)) :=
  ((dw.lo.tab (show FnV A (fun x i => bound P mixed (lo (pred (look (w x) i)))) from
    bound_code P mixed (dw.up.look (Num.norm (V.last A))).pred.lo)).hi).s

theorem stage_bounded (P : RawPlan M) (mixed : Prop) {w j : N M} (jh : j < lo w) :
    bound P mixed (lo (pred (look w j))) ≤ stageBound P mixed w := by
  have x := IU4101LookupBank.stack_traces_bound (f:=fun i => bound P mixed (lo (pred (look w i))))
    (graph_exists (bound_code P mixed ((Num.const w).look (Num.norm (V.root M))).pred.lo)) jh
  unfold stageBound tab
  rw [hi_cp]
  exact ll x (le_of_lt (next _))

/-- Replacing a residual prototype by its numerical finite script,
    before rendering identical lower/upper records, preserves the
    exact signed raw row. The truncation need not preserve other tests. -/
theorem rendered_script_row (P : RawPlan M) {C B z s p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s) (raw : IU311Internal.Raw M p K)
    (qX : M.mem q P.X) (mixed : Prop) (mW : HasPaths P → mixed) (hL : mixed → Unbounded P.L)
    (w rank : N M) (table : Real M) (L U : N M) :
    let n := stageBound P mixed w
    let r := residual P (natScript P q n) (bitScript P q n)
    IU4102.row B w.v (render P.a z s p x r rank table (frontier L) (frontier U)) ↔
      IU4102.row B w.v (render P.a z s p x q rank table (frontier L) (frontier U)) := by
  let n := stageBound P mixed w
  let r := residual P (natScript P q n) (bitScript P q n)
  let y := render P.a z s p x r rank table (frontier L) (frontier U)
  let v := render P.a z s p x q rank table (frontier L) (frontier U)
  have rX := residual_raw P (natScript P q n) (bitScript P q n)
  have yy := render_actual (x:=x) rank table (frontier_inside L) (frontier_inside U) raw za sa zv one rX
  have vv := render_actual (x:=x) rank table (frontier_inside L) (frontier_inside U) raw za sa zv one qX
  have yX : M.mem y P.X := yy.1
  have vX : M.mem v P.X := vv.1
  have agree := residual_agrees P mixed hL q n
  change IU4102.row B w.v y ↔ IU4102.row B w.v v
  rw [basis.rows,basis.rows,and_iff_right yX,and_iff_right vX,AllTests,AllTests]
  have each (j : N M) (jh : j < lo w) :
      IU4102.row P.O (lo (pred (look w j))).v y ↔ IU4102.row P.O (lo (pred (look w j))).v v := by
    let u := lo (pred (look w j))
    by_cases co : ∃ i k l m, readCoord P u.v i k l m
    · obtain ⟨i,k,l,m,co⟩ := co
      have original := bound_spec P mixed mW (fun p => hL (mW p)) u q r qX rX
        (agree_mono P mixed (stage_bounded P mixed jh) agree)
      rw [oldRow_test P co,oldRow_test P co,and_iff_right qX,and_iff_right rX] at original
      rw [oldRow_test P co,oldRow_test P co,and_iff_right yX,and_iff_right vX]
      by_cases zi : i = z
      · subst i
        refine test_of_read P yX vX (fun _ => ?_)
        have ne : z ≠ s := fun e => zv z ((e.symm ▸ one z).mpr (.inr rfl))
        unfold y v render
        rw [patch_read_other za ne,patch_read_other za ne,patch_read_same za,patch_read_same za]
      · by_cases si : i = s
        · subst i
          refine test_of_read P yX vX (fun _ => ?_)
          unfold y v render
          rw [patch_read_same sa,patch_read_same sa]
        · exact (test_of_read P yX rX (fun a => yy.2.2.2 _ a zi si)).trans
            (original.symm.trans (test_of_read P vX qX (fun a => vv.2.2.2 _ a zi si)).symm)
    · rw [oldRow_blank P u co,oldRow_blank P u co]
      exact iff_of_true yX vX
  have tests (j : N M) (jh : j < lo w) : Test C y (look w j) ↔ Test C v (look w j) := by
    unfold Test
    apply imp_congr_right
    intro _
    rw [basis.signed_rows,basis.signed_rows,and_iff_right yX,and_iff_right vX]
    unfold signed
    rw [each j jh]
  exact ⟨fun h j jh => (tests j jh).mp (h j jh),fun h j jh => (tests j jh).mpr (h j jh)⟩

private theorem request_from_bit (A : M.obj) (j k : N M) (t : Real M) (i : N M)
    (h : requestBit A j k = 1 ↔ bit t i = 1) : requestBit A j k = bit t i := by
  unfold requestBit bit at *
  by_cases a : M.mem k.v (read M A j.v) <;> by_cases b : M.mem i.v t.v
  · simp [a,b]
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b]

/-- Finite-script normalization preserves actual assigned prefix records
    and the signed row; only two internal numerals are needed for the
    residual prototype at each dense-open step. No arbitrary real is
    offered as a candidate for numerical minimization. -/
theorem next_numeric_open (P : RawPlan M) {C B z s G c D U Q p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (bank : RowBank P B z G c D U Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned p))
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (mixed : Prop) (mW : HasPaths P → mixed) (hL : mixed → Unbounded P.L)
    (rank w j : N M) (table : Real M) (up : UpperArm table) (dn : LowerArm table)
    {L T : N M} (old : Exact (Aligned p) z s x q rank table L T)
    (qw : IU4102.row B w.v q) :
    ∃ l u h f b : N M,
      let y := render P.a z s (Aligned p) x (residual P f b) rank table (frontier l) (frontier u)
      Initial L l ∧ Initial T u ∧ M.mem y P.X ∧ Exact (Aligned p) z s x y rank table l u ∧
      IU4102.row B h.v y ∧
      (∀ r, IU4102.row B h.v r → IU4102.row B w.v r ∧ M.mem r (read M U j.v)) := by
  obtain ⟨l,u,h,q',il,iu,qr,e',hr,cert⟩ :=
    next_open_step P basis za sa zv one chart dense bank sections raw qX rank w j table up dn old qw
  obtain ⟨l',u',ll,uu,_,_,mat,hit⟩ :=
    finite_row_extension P basis za sa zv one qr raw h rank table up dn hr (e'.matches _)
  let n := stageBound P mixed h
  let f := natScript P q' n
  let b := bitScript P q' n
  let r := residual P f b
  let y := render P.a z s (Aligned p) x r rank table (frontier l') (frontier u')
  have row' : IU4102.row B h.v y :=
    (rendered_script_row P basis za sa zv one (aligned_raw raw).1 qr mixed mW hL h rank table l' u').mpr hit
  obtain ⟨yX,bot,ed,_⟩ := render_actual (x:=x) rank table
    (frontier_inside l') (frontier_inside u') (aligned_raw raw).1 za sa zv one (residual_raw P f b)
  change M.mem y P.X at yX
  refine ⟨l',u',h,f,b,initial_trans il ll,initial_trans iu uu,yX,
    ⟨mat.lower_diff,mat.upper_diff,mat.upper_valid,fun i _ => ?_,fun i k _ _ => ?_⟩,row',cert⟩
  · rw [lower_of_read]
    exact bot i
  · symm
    apply request_from_bit
    exact (rankone_test P sa one yX i k (0 : N M).v).symm.trans (ed i k)

end IU4101ResidualScript
