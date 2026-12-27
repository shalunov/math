import IU4101TwoSortStage
import IU4101ZeroPrefix

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101BottomBoard IU4101FiniteBasis IU4101SignedBasis IU4101TwoSortPhysical
open IU4101TwoSortStage IU4101LookupPoolAlignment IU4101DualSuccessorPlacement
open IU4101FirstSuccessorRestriction IU4101BottomRecords IU4102.Native Classical
noncomputable section
namespace IU4101RectangleRows
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 12500000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def lowerOf (z q : M.obj) :=
  IU311Internal.tab M M.omega (fun j => (IU4101ProductRows.zeroEncode (read M (read M q z) j)).v)

theorem lower_of_code {z q : Γ → M.obj} (dz : V A z) (dq : V A q) :
    V A (fun t => lowerOf (z t) (q t)) :=
  IU311Internal.vTab (V.const _) ((FnV.rd ((dq.up.rd dz.up).rd (V.last A))).tape.v)

theorem lower_of_read (z q : M.obj) (j : N M) :
    read M (lowerOf z q) j.v = (IU4101ProductRows.zeroEncode (read M (read M q z) j.v)).v :=
  (IU311Internal.tab_spec M.omega
    ((FnV.rd (((V.const q).rd (V.const z)).rd (V.root M))).tape.v)).2 _ j.ok

theorem lower_of_real (z q : M.obj) (j : N M) :
    M.mem (read M (lowerOf z q) j.v) (IU311Internal.Cantor M) := by
  rw [lower_of_read]
  exact (M.power_spec _ _).mpr (IU4101ProductRows.zeroEncode _).sub

theorem rankzero_test (P : RawPlan M) {z q : M.obj} (za : M.mem z P.a)
    (zv : IU4102.void z) (qX : M.mem q P.X) (k n : N M) (m : M.obj) :
    RawTest q z k.v n.v m ↔ m = (bit (view M (read M (lowerOf z q) k.v)) n).v := by
  let r : Real M := tape (fun _ => 0)
  have rc : M.mem r.v (IU311Internal.Cantor M) := (M.power_spec _ _).mpr r.sub
  let F := read M q z
  have rost := IU4101ZeroPrefix.physical_zero_roster za zv qX
  have e : patch P.a z q (bottomRoster (assembleBoard r.v F)) = q := by
    rw [decode_assembled P.H rost rc]
    exact patch_id P.H ((P.raw q).mp qX)
  have h := patched_bottom_test P.H za zv ((P.raw q).mp qX) (assembleBoard r.v F) k n m
  rw [lower_of_read]
  rwa [e,assembled_succ _ _ rc] at h

theorem rankone_test (P : RawPlan M) {z s q : M.obj} (sa : M.mem s P.a)
    (one : IU4102.succ z s) (qX : M.mem q P.X) (k n : N M) (m : M.obj) :
    RawTest q s k.v n.v m ↔ requestBit (read M q s) k n = 1 := by
  have raw := (P.raw q).mp qX
  have f := legal_read_old raw.family sa
  have g := raw.successor s z _ f one
  have v := legal_read_old g k.ok
  refine (rawTestBit raw f v one).trans ?_
  change M.mem n.v (read M (read M q s) k.v) ↔ _
  unfold requestBit
  by_cases e : M.mem n.v (read M (read M q s) k.v)
  · simp [e]
  · simp [e,(nz (M:=M)).symm]

private theorem rankzero_typed (P : RawPlan M) {q z k n m : M.obj} (qX : M.mem q P.X)
    (zv : IU4102.void z) (e : RawTest q z k n m) : M.mem k M.omega ∧ M.mem n M.omega := by
  have raw := (P.raw q).mp qX
  obtain ⟨f,b,v,v',r⟩ := e
  have d := raw.base z f v zv
  have v'' := (rawTestDigit raw v d v' (.inl zv)).mp ⟨f,b,v,v',r⟩
  exact ⟨(IU4103.typed d v').1,(IU4103.typed (IU4103.typed d v').2 v'').1⟩

private theorem rankone_typed (P : RawPlan M) {q z s k n m : M.obj} (qX : M.mem q P.X)
    (one : IU4102.succ z s) (e : RawTest q s k n m) : M.mem k M.omega ∧ M.mem n M.omega := by
  have raw := (P.raw q).mp qX
  obtain ⟨f,b,v,v',r⟩ := e
  have d := raw.successor s z f v one
  exact ⟨(IU4103.typed d v').1,(IU4103.typed d v').2 n
    ((rawTestBit raw v v' one).mp ⟨f,b,v,v',r⟩)⟩

private theorem rawtest_outside (P : RawPlan M) {q y i k n m : M.obj}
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

def radius (P : RawPlan M) (z s : M.obj) (w : N M) := cp (window P z w) (window P s w)

/-- Observable control of one *original signed basis row*. Once all its
    required finite bottom digits and first-successor rectangle agree,
    every other rank can be inherited literally from the prototype. No
    relative chart or altered basis is substituted for the given row. -/
theorem row_of_rectangles (P : RawPlan M) {C B z s q y : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s)
    (qX : M.mem q P.X) (yX : M.mem y P.X) (w : N M)
    (lower : ∀ k : N M, k < radius P z s w →
      IU311Internal.Near M (radius P z s w) (read M (lowerOf z q) k.v) (read M (lowerOf z y) k.v))
    (upper : ∀ j k : N M, j < radius P z s w → k < radius P z s w →
      requestBit (read M y s) j k = requestBit (read M q s) j k)
    (other : ∀ i, M.mem i P.a → i ≠ z → i ≠ s → read M y i = read M q i) :
    IU4102.row B w.v y ↔ IU4102.row B w.v q := by
  rw [basis.rows,basis.rows,and_iff_right yX,and_iff_right qX,AllTests,AllTests]
  have each (j : N M) (jh : j < lo w) :
      IU4102.row P.O (lo (pred (look w j))).v y ↔ IU4102.row P.O (lo (pred (look w j))).v q := by
    let u := lo (pred (look w j))
    by_cases co : ∃ i k n m, readCoord P u.v i k n m
    · obtain ⟨i,k,n,m,co⟩ := co
      rw [oldRow_test P co,oldRow_test P co,and_iff_right yX,and_iff_right qX]
      by_cases e : i = z
      · subst i
        by_cases kn : M.mem k M.omega ∧ M.mem n M.omega
        · let k' : N M := ⟨k,kn.1⟩
          let n' : N M := ⟨n,kn.2⟩
          have wd := demanded_lt P jh (k:=k') (n:=n') co
          have ki : k' < radius P z s w := tll (IU823FO.trans (next k') wd.1) (cpL _ _)
          have ni : n' < radius P z s w := tll wd.2 (cpL _ _)
          change RawTest y z k'.v n'.v m ↔ RawTest q z k'.v n'.v m
          rw [rankzero_test P za zv yX,rankzero_test P za zv qX]
          have eq := lower k' ki n' ni
          have p := view_eq (IU4101ProductRows.zeroEncode (read M (read M q z) k'.v))
          have q' := view_eq (IU4101ProductRows.zeroEncode (read M (read M y z) k'.v))
          rw [lower_of_read,lower_of_read,p,q']
          rw [lower_of_read,lower_of_read] at eq
          have diff : bit (IU4101ProductRows.zeroEncode (read M (read M q z) k'.v)) n' =
              bit (IU4101ProductRows.zeroEncode (read M (read M y z) k'.v)) n' := by
            unfold bit
            rw [propext eq]
          rw [diff]
        · exact ⟨fun h => (kn (rankzero_typed P yX zv h)).elim,fun h => (kn (rankzero_typed P qX zv h)).elim⟩
      · by_cases e' : i = s
        · subst i
          by_cases kn : M.mem k M.omega ∧ M.mem n M.omega
          · let k' : N M := ⟨k,kn.1⟩
            let n' : N M := ⟨n,kn.2⟩
            have wd := demanded_lt P jh (k:=k') (n:=n') co
            have ki : k' < radius P z s w := tll (IU823FO.trans (next k') wd.1) (cpR _ _)
            have ni : n' < radius P z s w := tll wd.2 (cpR _ _)
            change RawTest y s k'.v n'.v m ↔ RawTest q s k'.v n'.v m
            rw [rankone_test P sa one yX,rankone_test P sa one qX,upper k' n' ki ni]
          · exact ⟨fun h => (kn (rankone_typed P yX one h)).elim,fun h => (kn (rankone_typed P qX one h)).elim⟩
        · exact rawtest_outside P qX yX (fun ia => other i ia e e')
    · rw [oldRow_blank P u co,oldRow_blank P u co]
      exact iff_of_true yX qX
  have testEq (j : N M) (jh : j < lo w) :
      Test C y (look w j) ↔ Test C q (look w j) := by
    unfold Test
    apply imp_congr_right
    intro _
    rw [basis.signed_rows,basis.signed_rows,and_iff_right yX,and_iff_right qX]
    unfold signed
    rw [each j jh]
  exact ⟨fun h j jh => (testEq j jh).mp (h j jh),fun h j jh => (testEq j jh).mpr (h j jh)⟩

def frontier (L : N M) : Fn M := fun j => look L j

theorem frontier_inside (L : N M) : Inside (frontier L) :=
  graph_exists ((Num.const L).look (Num.norm (V.root M)))

private theorem requests_eq (A B : M.obj) (j k : N M)
    (h : requestBit A j k = 1 ↔ requestBit B j k = 1) :
    requestBit A j k = requestBit B j k := by
  unfold requestBit at *
  by_cases a : M.mem k.v (read M A j.v) <;> by_cases b : M.mem k.v (read M B j.v)
  · simp [a,b]
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b]

/-- An internally finite matched rectangle, long enough for the chosen
    original signed row, already supplies a physical raw point in that
    very row. Padding is used only to witness this *finite* occupancy,
    not for any completed enumeration or range theorem. -/
theorem rendered_row (P : RawPlan M) {C B z s p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s)
    (qX : M.mem q P.X) (raw : IU311Internal.Raw M p K)
    (w rank : N M) (table : Real M) {L U : N M}
    (lb : radius P z s w ≤ lo L) (ub : radius P z s w ≤ lo U)
    (match' : Matches p z s x (lowerOf z q) (read M q s) rank (radius P z s w) table L U) :
    let y := render P.a z s p x q rank table (frontier L) (frontier U)
    M.mem y P.X ∧ (IU4102.row B w.v y ↔ IU4102.row B w.v q) := by
  let y := render P.a z s p x q rank table (frontier L) (frontier U)
  obtain ⟨yX,bb,sb,other⟩ := render_actual rank table (frontier_inside L)
    (frontier_inside U) raw za sa zv one qX
  change M.mem y P.X at yX
  refine ⟨yX,row_of_rectangles P basis za sa zv one qX yX w ?_ ?_ other⟩
  · intro k kh
    have e := bb k
    change (IU4101ProductRows.zeroEncode (read M (read M y z) k.v)).v =
      outputAt p z x (look L k) at e
    rw [lower_of_read z y,e]
    exact match'.lower_near k (tll kh lb)
  · intro j k jh kh
    apply requests_eq
    have a := (rankone_test P sa one yX j k (0 : N M).v).symm
    have b := sb j k
    change RawTest y s j.v k.v (0 : N M).v ↔
      bit table (edgeIndex z s x rank (look L k) (look U j)) = 1 at b
    exact a.trans (b.trans (by rw [match'.edge j k (tll jh ub) (tll kh lb)]))

/-- Actual finite signed-row occupancy with both old frontiers fixed,
    complete semantic matching and the original physical prototype law.
    The row can involve arbitrary third and higher raw ranks. -/
theorem finite_row_extension (P : RawPlan M) {C B z s p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s)
    (qX : M.mem q P.X) (raw : IU311Internal.Raw M p K) (w rank : N M) (table : Real M)
    (upper : UpperArm table) (lower : LowerArm table) {L U : N M}
    (h : IU4102.row B w.v q)
    (old : Matches (Aligned p) z s x (lowerOf z q) (read M q s) rank (radius P z s w) table L U) :
    ∃ L' U' : N M, Initial L L' ∧ Initial U U' ∧ radius P z s w ≤ lo L' ∧
      radius P z s w ≤ lo U' ∧
      Matches (Aligned p) z s x (lowerOf z q) (read M q s) rank (radius P z s w) table L' U' ∧
      IU4102.row B w.v (render P.a z s (Aligned p) x q rank table (frontier L') (frontier U')) := by
  obtain ⟨l,u,il,iu,lb,ub,al⟩ :=
    fill_rectangle raw upper lower (lower_of_real z q) old (radius P z s w)
  have r := rendered_row P basis za sa zv one qX (aligned_raw raw).1 w rank table lb ub al
  exact ⟨l,u,il,iu,lb,ub,al,r.2.mpr h⟩

end IU4101RectangleRows
