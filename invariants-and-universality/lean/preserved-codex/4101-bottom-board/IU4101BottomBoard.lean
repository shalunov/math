import IU4101Dictionary
import IU4102RawAddressProduct
import IU311InternalPoolSections
import IU4101RawInitial
import IU4101LookupBank

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101RawPayload IU4102.Native Classical
noncomputable section
namespace IU4101BottomBoard
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def ZeroRoster (M : Model.{u}) (F : M.obj) :=
  IU4102.graph F (IU4102.el M.omega) (fun x => IU4102.graph x (IU4102.el M.omega) Bits)

def patchVal (z D F i : M.obj) := if i = z then F else read M D i

theorem patch_code {z D F i : Γ → M.obj} (dz : V A z) (dD : V A D) (dF : V A F) (di : V A i) :
    V A (fun t => patchVal (z t) (D t) (F t) (i t)) :=
  V.ite (di.eq dz) dF (dD.rd di)

def patch (a z D F : M.obj) := graphSet a (patchVal z D F)

theorem patch_fo {a z D F : Γ → M.obj} (da : V A a) (dz : V A z)
    (dD : V A D) (dF : V A F) : V A (fun t => patch (a t) (z t) (D t) (F t)) :=
  graphSet_code da (patch_code dz.up dD.up dF.up (V.last A))

theorem patch_graph (a z D F : M.obj) :
    IU4102.fam (patch a z D F) (IU4102.el a) ∧
    ∀ i v, IU4102.val (patch a z D F) i v ↔ M.mem i a ∧ v = patchVal z D F i :=
  built_graph a (patch_code (V.const z) (V.const D) (V.const F) (V.root M))
    (fun _ _ => trivial)

theorem patch_read_same {a z D F : M.obj} (hz : M.mem z a) :
    read M (patch a z D F) z = F := by
  have g := patch_graph a z D F
  exact read_old g.1 ((g.2 _ _).mpr ⟨hz,by simp [patchVal]⟩)

theorem patch_read_other {a z D F i : M.obj} (hi : M.mem i a) (ne : i ≠ z) :
    read M (patch a z D F) i = read M D i := by
  have g := patch_graph a z D F
  exact read_old g.1 ((g.2 _ _).mpr ⟨hi,by simp [patchVal,ne]⟩)

theorem patch_raw (H : IU4102.ZF M.obj) {a z D F : M.obj} (vz : IU4102.void z)
    (raw : RawAddressData M.omega a D) (bottom : ZeroRoster M F) :
    RawAddressData M.omega a (patch a z D F) := by
  have g := patch_graph a z D F
  refine ⟨g.1,?_,?_,?_⟩
  · intro i f v vi
    have ez := IU4103.emptyEq H vi vz
    subst i
    have e := ((g.2 _ _).mp v).2
    rw [e,patchVal,ite_eq_left rfl]
    exact bottom
  · intro i j f v s
    have ne : i ≠ z := fun e => vz j (e ▸ (s j).mpr (.inr rfl))
    obtain ⟨ia,e⟩ := (g.2 _ _).mp v
    have e' : f = read M D i := by simpa [patchVal,ne] using e
    exact e'.symm ▸ raw.successor i j _ (legal_read_old raw.family ia) s
  · intro i f v l
    have ne : i ≠ z := fun e => l.1 (e.symm ▸ vz)
    obtain ⟨ia,e⟩ := (g.2 _ _).mp v
    have e' : f = read M D i := by simpa [patchVal,ne] using e
    exact e'.symm ▸ raw.limit i _ (legal_read_old raw.family ia) l

theorem patch_id (H : IU4102.ZF M.obj) {a z D : M.obj} (raw : RawAddressData M.omega a D) :
    patch a z D (read M D z) = D := by
  let F := read M D z
  have g := patch_graph a z D F
  apply IU4101TargetRows.old_graph_eq_read H g.1 raw.family
  intro i ia
  by_cases h : i = z
  · subst i
    exact patch_read_same ia
  · exact patch_read_other ia h

theorem patch_twice (H : IU4102.ZF M.obj) {a z D F G : M.obj} :
    patch a z (patch a z D F) G = patch a z D G := by
  have g := patch_graph a z (patch a z D F) G
  have h := patch_graph a z D G
  apply IU4101TargetRows.old_graph_eq_read H g.1 h.1
  intro i ia
  by_cases e : i = z
  · subst i
    rw [patch_read_same ia,patch_read_same ia]
  · rw [patch_read_other ia e,patch_read_other ia e,patch_read_other ia e]

/-- Moving only the physical bottom roster leaves all other raw
    rank data untouched, even at limit ranks. -/
theorem patch_other_test {a z D F i k n m : M.obj} (hi : M.mem i a) (ne : i ≠ z)
    (raw : RawAddressData M.omega a D) :
    RawTest (patch a z D F) i k n m ↔ RawTest D i k n m := by
  have g := patch_graph a z D F
  have same (x : M.obj) : IU4102.val (patch a z D F) i x ↔ IU4102.val D i x := by
    constructor
    · intro v
      exact (read_old g.1 v) ▸ (patch_read_other hi ne).symm ▸ legal_read_old raw.family hi
    · intro v
      exact ((read_old raw.family v).symm ▸ patch_read_other hi ne) ▸ legal_read_old g.1 hi
  unfold RawTest
  exact exists_congr fun f => exists_congr fun d => and_congr (same f) Iff.rfl

/-- Each positive numerical board slot supplies a separate physical
    rank-zero payload. Board slot zero is reserved for the other ranks. -/
def bottomDatum (b : M.obj) (k : N M) :=
  graphOf (bit (view M (read M b (IU823FO.S k).v)))

def bottomRoster (b : M.obj) :=
  graphSet M.omega (fun k => bottomDatum b (asN M k))

theorem bottom_datum_code {b : Γ → M.obj} (db : V A b) {k : Γ → N M} (dk : Num A k) :
    V A (fun t => bottomDatum (b t) (k t)) :=
  (RV.view (db.rd dk.s.v)).bit.graph

theorem bottom_roster_code {b : Γ → M.obj} (db : V A b) :
    V A (fun t => bottomRoster (b t)) :=
  graphSet_code (V.const M.omega) (bottom_datum_code db.up (Num.norm (V.last A)))

private theorem graph_bits (x : Real M) :
    IU4102.graph (graphOf (bit x)) (IU4102.el M.omega) Bits := by
  have g := (bitIn x).graph
  have q := (numeric_play_iff (graphOf (bit x))).mpr (g.fun_eq.symm ▸ g)
  refine ⟨?_,q.2⟩
  intro p hp
  obtain ⟨i,rfl⟩ := (g p).mp hp
  refine ⟨i.v,(bit x i).v,i.ok,?_,(pair_iff _ _ _).mpr rfl⟩
  unfold bit
  split
  · exact .inr ⟨M.empty,M.empty_spec,fun z => IU633FO.succMem (i:=(0 : N M)) (x:=z)⟩
  · exact .inl M.empty_spec

theorem bottom_roster_actual (b : M.obj) : ZeroRoster M (bottomRoster b) ∧
    ∀ k : N M, IU4102.val (bottomRoster b) k.v (bottomDatum b k) := by
  obtain ⟨g,v⟩ := built_graph M.omega (P:=fun x => IU4102.graph x (IU4102.el M.omega) Bits)
    (bottom_datum_code (V.const b) (Num.norm (V.root M))) (fun k _ => graph_bits _)
  exact ⟨g,fun k => (v _ _).mpr ⟨k.ok,by rw [asN_v]⟩⟩

theorem bottom_datum_read (b : M.obj) (k n : N M) (m : M.obj) :
    IU4102.val (bottomDatum b k) n.v m ↔
      m = (bit (view M (read M b (IU823FO.S k).v)) n).v := by
  let r := view M (read M b (IU823FO.S k).v)
  have e : IU4102.val (bottomDatum b k) n.v (bit r n).v :=
    (val_iff _ _ _).mpr (((bitIn r).graph _).mpr ⟨n,rfl⟩)
  exact ⟨fun h => IU4103.unique (graph_bits r) h e,fun h => h.symm ▸ e⟩

theorem patched_bottom_test (H : IU4102.ZF M.obj) {a z D : M.obj}
    (hz : M.mem z a) (zero : IU4102.void z) (raw : RawAddressData M.omega a D)
    (b : M.obj) (k n : N M) (m : M.obj) :
    RawTest (patch a z D (bottomRoster b)) z k.v n.v m ↔
      m = (bit (view M (read M b (IU823FO.S k).v)) n).v := by
  have g := bottom_roster_actual b
  have gp := patch_raw H zero raw g.1
  have e : IU4102.val (patch a z D (bottomRoster b)) z (bottomRoster b) := by
    have ex := legal_read_old gp.family hz
    rw [patch_read_same (D:=D) (F:=bottomRoster b) hz] at ex
    exact ex
  exact (rawTestDigit gp e g.1 (g.2 k) (.inl zero)).trans (bottom_datum_read b k n m)

def goodBoard (G b : M.obj) :=
  IU311Internal.ArrayOn M M.omega b ∧ M.mem (read M b (0 : N M).v) G

def physicalBoard (a z c b : M.obj) :=
  patch a z (backRead c (read M b (0 : N M).v)) (bottomRoster b)

theorem physical_board_code {a z c b : Γ → M.obj} (da : V A a) (dz : V A z)
    (dc : V A c) (db : V A b) : V A (fun t => physicalBoard (a t) (z t) (c t) (b t)) :=
  patch_fo da dz (backRead_code dc (db.rd (V.const (0 : N M).v))) (bottom_roster_code db)

theorem physical_board_X (H : IU4102.ZF M.obj) {a z X B G c b : M.obj}
    (zero : IU4102.void z)
    (raw : ∀ D, M.mem D X ↔ RawAddressData M.omega a D)
    (ch : Chart X B G c) (board : goodBoard G b) : M.mem (physicalBoard a z c b) X := by
  obtain ⟨D,e⟩ := ch.onto _ board.2
  have hx := (IU4103.typed ch.graph e).1
  have rd : backRead c (read M b (0 : N M).v) = D :=
    pick_spec ((val_iff _ _ _).mp e)
      (fun _ v => ch.injective _ _ _ ((val_iff _ _ _).mpr v) e)
  unfold physicalBoard
  rw [rd]
  exact (raw _).mpr (patch_raw H zero ((raw _).mp hx) (bottom_roster_actual b).1)

open IU4101PhysicalTopology IU4101FiniteBasis IU4101SignedBasis in
def BottomIndex (P : RawPlan M) (z : M.obj) (i : N M) :=
  ∃ k n m, readCoord P i.v z k n m

open IU4101PhysicalTopology in
theorem bottom_index_code (P : RawPlan M) (z : M.obj) {i : Γ → N M} (di : Num A i) :
    D A (fun x => BottomIndex P z (i x)) := by
  let s := fun n => match n with
    | 3 => fun x => (i x).v
    | 4 => fun _ => z
    | 5 => fun _ => P.J
    | 6 => fun _ => P.S
    | 7 => fun _ => P.z
    | 8 => fun _ => P.u
    | 9 => fun _ => P.v
    | _ => fun _ => P.t
  have h (n : Nat) : V A (s n) := by
    rcases n with _|_|_|_|_|_|_|_|_|_|n <;> first | exact di.v | exact V.const _
  have e := IU4101RawCoordinates.of_formula (IU4103.Form.ex (IU4103.Form.ex (IU4103.Form.ex
    (coordinateReadF 8 9 10 11 12 13 6 7 2 1 0)))) h
  exact e.congr (fun x => by
    simp only [BottomIndex,readCoord,IU4103.Form.exS,coordinateReadS,IU4102.push,s])

open IU4101PhysicalTopology in
def keepField (P : RawPlan M) (z : M.obj) (bot : Bool) (k : N M) :=
  if (BottomIndex P z (lo (pred k)) ↔ bot = true) then k else 0

open IU4101PhysicalTopology in
def filterWord (P : RawPlan M) (z : M.obj) (bot : Bool) (w : N M) :=
  tab (lo w) (fun j => keepField P z bot (look w j))

open IU4101PhysicalTopology in
theorem keep_code (P : RawPlan M) (z : M.obj) (bot : Bool) {k : Γ → N M} (dk : Num A k) :
    Num A (fun x => keepField P z bot (k x)) := by
  have b : D A (fun _ => bot = true) := by
    cases bot
    · exact (D.no A).congr (fun _ => by simp)
    · exact (D.no A).neg.congr (fun _ => by simp)
  exact Num.cond ((bottom_index_code P z dk.pred.lo).iff b) dk (Num.const 0)

open IU4101PhysicalTopology in
theorem filter_code (P : RawPlan M) (z : M.obj) (bot : Bool) {w : Γ → N M} (dw : Num A w) :
    Num A (fun x => filterWord P z bot (w x)) :=
  dw.lo.tab (show FnV A (fun x j => keepField P z bot (look (w x) j)) from
    keep_code P z bot (dw.up.look (Num.norm (V.last A))))

open IU4101PhysicalTopology IU4101FiniteBasis in
theorem filter_tests (P : RawPlan M) (z : M.obj) (bot : Bool) (C x : M.obj) (w : N M) :
    AllTests C x (filterWord P z bot w) ↔
      ∀ j : N M, j < lo w → (BottomIndex P z (lo (pred (look w j))) ↔ bot = true) →
        Test C x (look w j) := by
  have inside : Inside (fun j => keepField P z bot (look w j)) :=
    graph_exists (keep_code P z bot ((Num.const w).look (Num.norm (V.root M))))
  have read (j : N M) (hj : j < lo w) :
      look (filterWord P z bot w) j = keepField P z bot (look w j) := look_tab inside hj
  unfold AllTests
  have l : lo (filterWord P z bot w) = lo w := by unfold filterWord; rw [lo_tab]
  rw [l]
  constructor
  · intro f j hj t
    have h := f j hj
    rw [read j hj,keepField,ite_eq_left t] at h
    exact h
  · intro f j hj
    rw [read j hj,keepField]
    split
    · exact f _ hj ‹_›
    · exact fun e => (e rfl).elim

open IU4101PhysicalTopology in
theorem nonbottom_row_patch (P : RawPlan M) {z D F : M.obj} (zv : IU4102.void z)
    (dX : M.mem D P.X) (f : ZeroRoster M F) {i : N M} (nb : ¬ BottomIndex P z i) :
    IU4102.row P.O i.v (patch P.a z D F) ↔ IU4102.row P.O i.v D := by
  have raw := (P.raw D).mp dX
  have pX := (P.raw _).mpr (patch_raw P.H zv raw f)
  by_cases c : ∃ r k n m, readCoord P i.v r k n m
  · obtain ⟨r,k,n,m,c⟩ := c
    have ne : r ≠ z := fun e => nb (e ▸ ⟨k,n,m,c⟩)
    have same : RawTest (patch P.a z D F) r k n m ↔ RawTest D r k n m := by
      by_cases ra : M.mem r P.a
      · exact patch_other_test ra ne raw
      · have q := (P.raw _).mp pX
        exact ⟨fun ⟨s,d,e,h⟩ => (ra (IU4103.typed q.family e).1).elim,
          fun ⟨s,d,e,h⟩ => (ra (IU4103.typed raw.family e).1).elim⟩
    rw [oldRow_test P c,oldRow_test P c,and_iff_right pX,and_iff_right dX]
    exact same
  · rw [oldRow_blank P i c,oldRow_blank P i c]
    exact ⟨fun _ => dX,fun _ => pX⟩

open IU4101PhysicalTopology IU4101FiniteBasis IU4101SignedBasis in
theorem nonbottom_word_patch (P : RawPlan M) {C B z D F : M.obj}
    (basis : Refined P C B) (zv : IU4102.void z)
    (dX : M.mem D P.X) (f : ZeroRoster M F) (w : N M) :
    IU4102.row B (filterWord P z false w).v (patch P.a z D F) ↔
      IU4102.row B (filterWord P z false w).v D := by
  have pX := (P.raw _).mpr (patch_raw P.H zv ((P.raw D).mp dX) f)
  rw [basis.rows,basis.rows,and_iff_right pX,and_iff_right dX,filter_tests,filter_tests]
  have each (k : N M) (nb : ¬ BottomIndex P z (lo (pred k))) :
      Test C (patch P.a z D F) k ↔ Test C D k := by
    unfold Test
    rw [basis.signed_rows,basis.signed_rows,and_iff_right pX,and_iff_right dX]
    unfold signed
    rw [nonbottom_row_patch P zv dX f nb]
  constructor
  · intro h j jt je
    exact (each _ (fun p => Bool.noConfusion (je.mp p))).mp (h j jt je)
  · intro h j jt je
    exact (each _ (fun p => Bool.noConfusion (je.mp p))).mpr (h j jt je)

open IU4101PhysicalTopology in
theorem bottom_row_two_patches (P : RawPlan M) {z D D' F : M.obj}
    (za : M.mem z P.a) (zv : IU4102.void z) (dX : M.mem D P.X) (dX' : M.mem D' P.X)
    (f : ZeroRoster M F) {i : N M} (yes : BottomIndex P z i) :
    IU4102.row P.O i.v (patch P.a z D F) ↔ IU4102.row P.O i.v (patch P.a z D' F) := by
  obtain ⟨k,n,m,c⟩ := yes
  have rp := patch_raw P.H zv ((P.raw D).mp dX) f
  have rp' := patch_raw P.H zv ((P.raw D').mp dX') f
  have pX := (P.raw _).mpr rp
  have pX' := (P.raw _).mpr rp'
  rw [oldRow_test P c,oldRow_test P c,and_iff_right pX,and_iff_right pX']
  have l : IU4102.val (patch P.a z D F) z F := by
    have v := legal_read_old rp.family za
    rw [patch_read_same (D:=D) (F:=F) za] at v
    exact v
  have r : IU4102.val (patch P.a z D' F) z F := by
    have v := legal_read_old rp'.family za
    rw [patch_read_same (D:=D') (F:=F) za] at v
    exact v
  have same {D : M.obj} (raw : RawAddressData M.omega P.a D) (v : IU4102.val D z F) :
      RawTest D z k n m ↔ ∃ q, IU4102.val F k q ∧ IU4102.val q n m := by
    constructor
    · rintro ⟨G,q,d,kq,t⟩
      have u := IU4103.unique raw.family d v
      subst G
      exact ⟨q,kq,(rawTestDigit raw v f kq (.inl zv)).mp ⟨F,q,v,kq,t⟩⟩
    · rintro ⟨q,kq,h⟩
      exact (rawTestDigit raw v f kq (.inl zv)).mpr h
  exact (same rp l).trans (same rp' r).symm

open IU4101PhysicalTopology IU4101FiniteBasis IU4101SignedBasis in
theorem bottom_word_two_patches (P : RawPlan M) {C B z D D' F : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (dX : M.mem D P.X) (dX' : M.mem D' P.X) (f : ZeroRoster M F) (w : N M) :
    IU4102.row B (filterWord P z true w).v (patch P.a z D F) ↔
       IU4102.row B (filterWord P z true w).v (patch P.a z D' F) := by
  have pX := (P.raw _).mpr (patch_raw P.H zv ((P.raw D).mp dX) f)
  have pX' := (P.raw _).mpr (patch_raw P.H zv ((P.raw D').mp dX') f)
  rw [basis.rows,basis.rows,and_iff_right pX,and_iff_right pX',filter_tests,filter_tests]
  have each (k : N M) (b : BottomIndex P z (lo (pred k))) :
      Test C (patch P.a z D F) k ↔ Test C (patch P.a z D' F) k := by
    unfold Test
    rw [basis.signed_rows,basis.signed_rows,and_iff_right pX,and_iff_right pX']
    unfold signed
    rw [bottom_row_two_patches P za zv dX dX' f b]
  exact ⟨fun h j jt p => (each _ (p.mpr rfl)).mp (h j jt p),
    fun h j jt p => (each _ (p.mpr rfl)).mpr (h j jt p)⟩

open IU4101PhysicalTopology IU4101FiniteBasis IU4101SignedBasis in
theorem split_word (P : RawPlan M) {C B z x : M.obj} (basis : Refined P C B)
    (xX : M.mem x P.X) (w : N M) :
    IU4102.row B w.v x ↔ IU4102.row B (filterWord P z true w).v x ∧
      IU4102.row B (filterWord P z false w).v x := by
  rw [basis.rows,basis.rows,basis.rows,and_iff_right xX,and_iff_right xX,and_iff_right xX,
    filter_tests,filter_tests]
  constructor
  · exact fun h => ⟨fun j jt _ => h j jt,fun j jt _ => h j jt⟩
  · rintro ⟨b,o⟩ j jt
    by_cases yes : BottomIndex P z (lo (pred (look w j)))
    · exact b j jt ⟨fun _ => rfl,fun _ => yes⟩
    · exact o j jt ⟨fun h => (yes h).elim,fun h => Bool.noConfusion h⟩

open IU4101PhysicalTopology IU4101FiniteBasis IU4101SignedBasis in
/-- Restore a given finite residual cylinder after substituting a
    new bottom. The finite signed requirements split exactly over
    the two factors, with genuine blank tests allowed. -/
theorem patch_split_word (P : RawPlan M) {C B z x y : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (xX : M.mem x P.X) (yX : M.mem y P.X) (w : N M) :
    IU4102.row B w.v (patch P.a z x (read M y z)) ↔
      IU4102.row B (filterWord P z true w).v y ∧ IU4102.row B (filterWord P z false w).v x := by
  have yr := (P.raw y).mp yX
  have f : ZeroRoster M (read M y z) := yr.base _ _ (legal_read_old yr.family za) zv
  have pX := (P.raw _).mpr (patch_raw P.H zv ((P.raw x).mp xX) f)
  rw [split_word P basis pX,
    bottom_word_two_patches P basis za zv xX yX f,
    nonbottom_word_patch P basis zv xX f,
    patch_id P.H yr]

open IU4101PhysicalTopology in
theorem zero_coord_code (P : RawPlan M) (z : M.obj) {j k n m : Γ → N M}
    (dj : Num A j) (dk : Num A k) (dn : Num A n) (dm : Num A m) :
    D A (fun x => readCoord P (j x).v z (k x).v (n x).v (m x).v) := by
  let s := fun t => match t with
    | 6 => fun x => (j x).v
    | 7 => fun _ => z
    | 8 => fun x => (k x).v
    | 9 => fun x => (n x).v
    | 10 => fun x => (m x).v
    | 0 => fun _ => P.J
    | 1 => fun _ => P.S
    | 2 => fun _ => P.z
    | 3 => fun _ => P.u
    | 4 => fun _ => P.v
    | _ => fun _ => P.t
  have h (t : Nat) : V A (s t) := by
    rcases t with _|_|_|_|_|_|_|_|_|_|_|t <;> first | exact dj.v | exact dk.v | exact dn.v | exact dm.v | exact V.const _
  exact (IU4101RawCoordinates.of_formula (coordinateReadF 0 1 2 3 4 5 6 7 8 9 10) h).congr
    (fun x => coordinateReadS (fun t => s t x) 0 1 2 3 4 5 6 7 8 9 10)

open IU4101PhysicalTopology in
def coordOf (P : RawPlan M) (z : M.obj) (k n m : N M) :=
  pick 0 (TraceP.Least (fun j => readCoord P j.v z k.v n.v m.v))

open IU4101PhysicalTopology in
theorem coord_of_code (P : RawPlan M) (z : M.obj) {k n m : Γ → N M}
    (dk : Num A k) (dn : Num A n) (dm : Num A m) :
    Num A (fun x => coordOf P z (k x) (n x) (m x)) := by
  unfold coordOf TraceP.Least
  apply Num.pick
  let j := Num.norm (V.last A)
  apply D.and (zero_coord_code P z j dk.up dn.up dm.up)
  apply D.allN
  let y := Num.norm (V.last A.up)
  exact (y.lt j.up).imp (zero_coord_code P z y dk.up.up dn.up.up dm.up.up).neg

open IU4101PhysicalTopology in
theorem coord_of_read (P : RawPlan M) {z : M.obj} (za : M.mem z P.a) (k n m : N M) :
    readCoord P (coordOf P z k n m).v z k.v n.v m.v := by
  obtain ⟨j,jw,h⟩ := P.places.onto z k.v n.v m.v za k.ok n.ok m.ok
  obtain ⟨a,ha⟩ := TraceP.least_exists (p:=fun j => readCoord P j.v z k.v n.v m.v)
    (zero_coord_code P z (Num.norm (V.root M)) (Num.const k) (Num.const n) (Num.const m)) ⟨⟨j,jw⟩,h⟩
  have e : coordOf P z k n m = a := pick_spec (p:=TraceP.Least (fun j => readCoord P j.v z k.v n.v m.v)) ha
    (fun _ h => anti (TraceP.Least.le h ha.1) (TraceP.Least.le ha h.1))
  rw [e]
  exact ha.1

open IU4101PhysicalTopology in
def boardDigit (b : M.obj) (slot t : N M) := bit (view M (read M b slot.v)) t

open IU4101PhysicalTopology IU4101SignedBasis in
def markField (P : RawPlan M) (z b p : M.obj) (r n j : N M) :=
  let slot := asN M (read M p (lo j).v)
  if lo j < r ∧ hi j < n ∧ slot ≠ 0 then
    IU823FO.S (positiveCode (coordOf P z (pred slot) (hi j) (boardDigit b slot (hi j))))
  else 0

open IU4101PhysicalTopology IU4101SignedBasis in
theorem mark_field_code (P : RawPlan M) (z : M.obj) {b p : Γ → M.obj} (db : V A b) (dp : V A p)
    {r n j : Γ → N M} (dr : Num A r) (dn : Num A n) (dj : Num A j) :
    Num A (fun x => markField P z (b x) (p x) (r x) (n x) (j x)) := by
  let t := Num.norm (dp.rd dj.lo.v)
  let m := (RV.view (db.rd t.v)).bit.call dj.hi
  exact Num.cond ((dj.lo.lt dr).and ((dj.hi.lt dn).and (t.eq (Num.const 0)).neg))
    (((coord_of_code P z t.pred dj.hi m).cp (Num.const 0)).s) (Num.const 0)

open IU4101PhysicalTopology in
def markWord (P : RawPlan M) (z b p : M.obj) (r n : N M) :=
  tab (IU823FO.S (cp r n)) (markField P z b p r n)

open IU4101PhysicalTopology in
theorem mark_word_code (P : RawPlan M) (z : M.obj) {b p : Γ → M.obj} (db : V A b) (dp : V A p)
    {r n : Γ → N M} (dr : Num A r) (dn : Num A n) :
    Num A (fun x => markWord P z (b x) (p x) (r x) (n x)) :=
  (dr.cp dn).s.tab (show FnV A (fun x j => markField P z (b x) (p x) (r x) (n x) j) from
    mark_field_code P z db.up dp.up dr.up dn.up (Num.norm (V.last A)))

private theorem pair_in_range {i j r n : N M} (ir : i < r) (jn : j < n) :
    cp i j < IU823FO.S (cp r n) := by
  apply IU823FO.trans _ (next _)
  apply cp_lt
  have h : plus i j < plus i n := strictR _ jn
  have q : plus i n ≤ plus r n := monoL _ (le_of_lt ir)
  exact tll h q

open IU4101PhysicalTopology IU4101FiniteBasis IU4101SignedBasis in
/-- One exact signed raw word captures all positive-slot tests of an
    internally finite board cylinder, with no bound on its external
    cardinality. Only the reserved extra chart slot is omitted. -/
theorem marks_capture (P : RawPlan M) {C B z D b b' roster : M.obj} {r n : N M}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (Dmem : M.mem D P.X) :
    IU4102.row B (markWord P z b roster r n).v (patch P.a z D (bottomRoster b')) ↔
      ∀ j : N M, j < r → ∀ k : N M, k < n →
        let a := asN M (read M roster j.v)
        a ≠ 0 → boardDigit b' a k = boardDigit b a k := by
  have raw := (P.raw D).mp Dmem
  have bottom := bottom_roster_actual b'
  have px := (P.raw _).mpr (patch_raw P.H zv raw bottom.1)
  rw [basis.rows,and_iff_right px]
  have inside : Inside (markField P z b roster r n) :=
    graph_exists (mark_field_code P z (V.const b) (V.const roster) (Num.const r) (Num.const n) (Num.norm (V.root M)))
  have test (i k : N M) (hr : i < r) (hn : k < n) (nz : asN M (read M roster i.v) ≠ 0) :
      Test C (patch P.a z D (bottomRoster b')) (markField P z b roster r n (cp i k)) ↔
        boardDigit b' (asN M (read M roster i.v)) k = boardDigit b (asN M (read M roster i.v)) k := by
    let a := asN M (read M roster i.v)
    have succpred : IU823FO.S (pred a) = a := by
      obtain ⟨u,h⟩ := (casesN a).resolve_left nz
      rw [h,pred_s]
    have w : markField P z b roster r n (cp i k) =
        IU823FO.S (positiveCode (coordOf P z (pred a) k (boardDigit b a k))) := by
      unfold markField
      rw [lo_cp,hi_cp,ite_eq_left ⟨hr,hn,nz⟩]
    rw [w,Test,pred_s,imp_iff_right (sn _),basis.signed_rows,and_iff_right px,pos_spec,
      oldRow_test P (coord_of_read P za (pred a) k (boardDigit b a k)),and_iff_right px]
    rw [patched_bottom_test P.H za zv raw b' (pred a) k _]
    change (boardDigit b a k).v = (boardDigit b' (IU823FO.S (pred a)) k).v ↔ _
    rw [succpred]
    exact ⟨fun h => N.ext h.symm,fun h => congrArg N.v h.symm⟩
  unfold AllTests markWord
  rw [lo_tab]
  dsimp only
  constructor
  · intro all j hr k hn nz
    exact (test j k hr hn nz).mp (by
      have h := all (cp j k) (pair_in_range hr hn)
      rwa [look_tab inside (pair_in_range hr hn)] at h)
  · intro all i ih
    rw [look_tab inside ih]
    obtain ⟨j,k,rfl⟩ := IU4101DenseMixed.pairing_onto i
    by_cases lr : j < r
    · by_cases ln : k < n
      · by_cases nz : asN M (read M roster j.v) = 0
        · unfold markField
          rw [lo_cp,hi_cp,ite_eq_right (fun h => h.2.2 nz)]
          exact fun e => (e rfl).elim
        · exact (test j k lr ln nz).mpr (all j lr k ln nz)
      · unfold markField
        simp only [lo_cp,hi_cp,ln,false_and,and_false,ite_false]
        exact fun e => (e rfl).elim
    · unfold markField
      simp only [lo_cp,hi_cp,lr,false_and,ite_false]
      exact fun e => (e rfl).elim

theorem board_digit_eq_iff {b b' : M.obj} (j k : N M) :
    boardDigit b j k = boardDigit b' j k ↔
      (M.mem k.v (read M b j.v) ↔ M.mem k.v (read M b' j.v)) := by
  have readBit (y : M.obj) :
      bit (view M y) k = if M.mem k.v y then 1 else 0 := by
    have h : Inside (fun n : N M => if M.mem n.v y then 1 else 0) :=
      graph_exists (Num.cond ((Num.norm (V.root M)).v.mem (V.const y)) (Num.const _) (Num.const _))
    unfold view
    rw [h.bit_tape]
    by_cases e : M.mem k.v y
    · simp [e,IU823FO.bool,nz]
    · simp [e,IU823FO.bool]
  unfold boardDigit
  rw [readBit,readBit]
  by_cases p : M.mem k.v (read M b j.v) <;> by_cases q : M.mem k.v (read M b' j.v)
  · simp [p,q]
  · simp [p,q,nz]
  · have rev : (0 : N M) ≠ 1 := (nz (M:=M)).symm
    simp [p,q,rev]
  · simp [p,q]

def arrayValue (p F : M.obj) (i : N M) :=
  if i = 0 then p else (IU4101ProductRows.zeroEncode (read M F (pred i).v)).v

def assembleBoard (p F : M.obj) := graphSet M.omega (fun i => arrayValue p F (asN M i))

theorem array_value_code {p F : Γ → M.obj} (dp : V A p) (dF : V A F)
    {i : Γ → N M} (di : Num A i) : V A (fun t => arrayValue (p t) (F t) (i t)) :=
  V.ite (di.eq (Num.const 0)) dp (FnV.rd (dF.rd di.pred.v)).tape.v

theorem assemble_board_code {p F : Γ → M.obj} (dp : V A p) (dF : V A F) :
    V A (fun t => assembleBoard (p t) (F t)) :=
  graphSet_code (V.const M.omega) (array_value_code dp.up dF.up (Num.norm (V.last A)))

theorem assembled_board (p F : M.obj) (pc : M.mem p (IU311Internal.Cantor M)) :
    IU311Internal.ArrayOn M M.omega (assembleBoard p F) ∧
      ∀ i : N M, read M (assembleBoard p F) i.v = arrayValue p F i := by
  obtain ⟨g,e⟩ := built_graph M.omega (P:=IU4102.el (IU311Internal.Cantor M))
    (array_value_code (V.const p) (V.const F) (Num.norm (V.root M)))
    (fun i _ => by
      unfold arrayValue
      split
      · exact pc
      · exact (M.power_spec _ _).mpr (IU4101ProductRows.zeroEncode _).sub)
  have rd (i : N M) : read M (assembleBoard p F) i.v = arrayValue p F i :=
    read_old g ((e _ _).mpr ⟨i.ok,by rw [asN_v]⟩)
  refine ⟨⟨?_,?_⟩,rd⟩
  · intro t
    constructor
    · intro h
      obtain ⟨i,y,iw,_,p⟩ := g.1 t h
      exact ⟨i,iw,(pair_iff _ _ _).mp p |>.trans (congrArg (M.ordered i)
        (read_old g ⟨t,h,p⟩).symm)⟩
    · rintro ⟨i,iw,rfl⟩
      exact (val_iff _ _ _).mp (legal_read_old g iw)
  · exact fun i iw => (IU4103.typed g (legal_read_old g iw)).2

theorem assembled_zero (p F : M.obj) (pc : M.mem p (IU311Internal.Cantor M)) :
    read M (assembleBoard p F) (0 : N M).v = p := by
  rw [(assembled_board _ _ pc).2]
  simp only [arrayValue,ite_true]

theorem assembled_succ (p F : M.obj) (pc : M.mem p (IU311Internal.Cantor M)) (i : N M) :
    read M (assembleBoard p F) (IU823FO.S i).v =
      (IU4101ProductRows.zeroEncode (read M F i.v)).v := by
  rw [(assembled_board _ _ pc).2,arrayValue,ite_eq_right (sn _),pred_s]

private theorem zero_encode_read {d : M.obj} (H : IU4102.ZF M.obj)
    (g : IU4102.graph d (IU4102.el M.omega) Bits) :
    graphOf (bit (IU4101ProductRows.zeroEncode d)) = d := by
  let p := IU4101ProductRows.zeroEncode d
  have h := graph_bits p
  apply IU4101TargetRows.old_graph_eq_read H h g
  intro x xw
  let j : N M := ⟨x,xw⟩
  have g' := legal_read_old g xw
  have e : read M (graphOf (bit p)) x = (bit p j).v :=
    read_old h ((val_iff _ _ _).mpr (((bitIn p).graph _).mpr ⟨j,rfl⟩))
  rw [e]
  have b : bit p j = IU823FO.bool (IU823FO.val M d j) :=
    (graph_exists ((FnV.rd (V.const d)).call (Num.norm (V.root M)))).bit_tape _
  rw [b]
  have r := (IU4103.typed g g').2
  rcases r with z|⟨z,zv,s⟩
  · have q : read M d x = M.empty := IU4103.emptyEq H z M.empty_spec
    unfold IU823FO.val IU823FO.bool
    rw [q,show asN M M.empty = (0 : N M) from asN_v 0]
    simp only [ite_true]
    rfl
  · have e : z = M.empty := IU4103.emptyEq H zv M.empty_spec
    subst z
    have u : read M d x = (1 : N M).v := by
      apply M.ext
      exact fun k => (s k).trans (IU633FO.succMem (i:=(0 : N M)) (x:=k)).symm
    unfold IU823FO.val IU823FO.bool
    rw [u,asN_v,ite_eq_right nz]

theorem decode_assembled (H : IU4102.ZF M.obj) {F : M.obj} (typed : ZeroRoster M F)
    {p : M.obj} (pc : M.mem p (IU311Internal.Cantor M)) :
    bottomRoster (assembleBoard p F) = F := by
  have b := bottom_roster_actual (assembleBoard p F)
  apply IU4101TargetRows.old_graph_eq_read H b.1 typed
  intro x xw
  let i : N M := ⟨x,xw⟩
  have typed' := (IU4103.typed typed (legal_read_old typed xw)).2
  rw [read_old b.1 (b.2 i)]
  unfold bottomDatum
  rw [assembled_succ _ _ pc,view_eq]
  exact zero_encode_read H typed'

/-- Surjectivity of the split board on the actual raw carrier, in the
    stronger form allowing an arbitrary independent residual chart
    point and an arbitrary independently chosen bottom roster. -/
theorem physical_board_assemble {a z X B G c D F p : M.obj}
    (H : IU4102.ZF M.obj) (ch : Chart X B G c)
    (pD : IU4102.val c D p) (pc : M.mem p (IU311Internal.Cantor M))
    (typed : ZeroRoster M F) :
    goodBoard G (assembleBoard p F) ∧
      physicalBoard a z c (assembleBoard p F) = patch a z D F := by
  have e : backRead c p = D :=
    pick_spec ((val_iff _ _ _).mp pD)
      (fun _ v => ch.injective _ _ _ ((val_iff _ _ _).mpr v) pD)
  refine ⟨⟨(assembled_board _ _ pc).1,?_⟩,?_⟩
  · rw [assembled_zero _ _ pc]
    exact (IU4103.typed ch.graph pD).2
  · unfold physicalBoard
    rw [assembled_zero _ _ pc,decode_assembled H typed pc,e]

open IU4101PhysicalTopology in
def demandPair (P : RawPlan M) (z : M.obj) (j : N M) :=
  pick 0 (fun q : N M => ∃ m, readCoord P j.v z (lo q).v (hi q).v m)

open IU4101PhysicalTopology in
theorem demand_pair_code (P : RawPlan M) (z : M.obj) {j : Γ → N M} (dj : Num A j) :
    Num A (fun t => demandPair P z (j t)) := by
  unfold demandPair
  apply Num.pick
  apply D.ex
  let q := (Num.norm (V.last A)).up
  let m := V.last A.up
  let s : Nat → ((Γ × M.obj) × M.obj) → M.obj := fun n => match n with
    | 6 => fun t => (j t.1.1).v
    | 7 => fun _ => z
    | 8 => fun t => (lo (asN M t.1.2)).v
    | 9 => fun t => (hi (asN M t.1.2)).v
    | 10 => fun t => t.2
    | 0 => fun _ => P.J
    | 1 => fun _ => P.S
    | 2 => fun _ => P.z
    | 3 => fun _ => P.u
    | 4 => fun _ => P.v
    | _ => fun _ => P.t
  have h (t : Nat) : V A.up.up (s t) := by
    rcases t with _|_|_|_|_|_|_|_|_|_|_|t <;> first
    | exact dj.up.up.v | exact q.lo.v | exact q.hi.v | exact m | exact V.const _
  exact (IU4101RawCoordinates.of_formula (coordinateReadF 0 1 2 3 4 5 6 7 8 9 10) h).congr
    (fun t => coordinateReadS (fun n => s n t) 0 1 2 3 4 5 6 7 8 9 10)

open IU4101PhysicalTopology in
theorem demand_pair_exact (P : RawPlan M) {z m : M.obj} {j k n : N M}
    (read : readCoord P j.v z k.v n.v m) : demandPair P z j = cp k n := by
  have good : ∃ a, readCoord P j.v z (lo (cp k n)).v (hi (cp k n)).v a := by
    rw [lo_cp,hi_cp]
    exact ⟨m,read⟩
  apply pick_spec (p:=fun q : N M => ∃ m, readCoord P j.v z (lo q).v (hi q).v m) good
  rintro q ⟨m',r⟩
  obtain ⟨_,u,v,_⟩ := P.places.unique _ _ _ _ _ _ _ _ _ r read
  exact (IU4101DenseMixed.pair_split q).symm.trans (by rw [N.ext u,N.ext v])

private theorem zero_test_typed {a z x k n m : M.obj} (zv : IU4102.void z)
    (raw : RawAddressData M.omega a x) (h : RawTest x z k n m) :
    M.mem k M.omega ∧ M.mem n M.omega := by
  obtain ⟨f,d,l,r,t⟩ := h
  have g := raw.base _ _ l zv
  have nt := IU4103.typed g r
  exact ⟨nt.1,(IU4103.typed nt.2 ((rawTestDigit raw l g r (.inl zv)).mp ⟨f,d,l,r,t⟩)).1⟩

open IU4101PhysicalTopology in
def demands (P : RawPlan M) (z : M.obj) (w j : N M) :=
  demandPair P z (lo (pred (look w j)))

open IU4101PhysicalTopology in
def window (P : RawPlan M) (z : M.obj) (w : N M) :=
  IU823FO.S (IU823FO.S (stack (demands P z w) (lo w)))

open IU4101PhysicalTopology in
theorem demands_inside (P : RawPlan M) (z : M.obj) (w : N M) : Inside (demands P z w) :=
  graph_exists (demand_pair_code P z ((Num.const w).look (Num.norm (V.root M))).pred.lo)

open IU4101PhysicalTopology in
theorem demanded_lt (P : RawPlan M) {z m : M.obj} {w j k n : N M}
    (jw : j < lo w) (r : readCoord P (lo (pred (look w j))).v z k.v n.v m) :
    IU823FO.S k < window P z w ∧ n < window P z w := by
  have step := IU4101LookupBank.stack_traces_bound (demands_inside P z w) jw
  change demandPair P z (lo (pred (look w j))) ≤ _ at step
  rw [demand_pair_exact P r] at step
  have q := ll (cpL k n) step
  have p := ll (cpR k n) step
  exact ⟨llt (monoS q) (next _),llt p (IU823FO.trans (next _) (next _))⟩

open IU4101PhysicalTopology IU4101FiniteBasis IU4101SignedBasis in
theorem board_determines_bottom_word (P : RawPlan M) {C B z D D' b b' : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (dX : M.mem D P.X) (dX' : M.mem D' P.X) (w : N M)
    (box : IU311Internal.cylinder M (window P z w).v (window P z w) b b') :
    IU4102.row B (filterWord P z true w).v (patch P.a z D (bottomRoster b)) ↔
      IU4102.row B (filterWord P z true w).v (patch P.a z D' (bottomRoster b')) := by
  let O := patch P.a z D (bottomRoster b)
  let O' := patch P.a z D' (bottomRoster b')
  have dr := (P.raw D).mp dX
  have dr' := (P.raw D').mp dX'
  have l : RawAddressData M.omega P.a O := patch_raw P.H zv dr (bottom_roster_actual b).1
  have r' : RawAddressData M.omega P.a O' := patch_raw P.H zv dr' (bottom_roster_actual b').1
  have lx := (P.raw _).mpr l
  have rx := (P.raw _).mpr r'
  change IU4102.row B (filterWord P z true w).v O ↔ IU4102.row B (filterWord P z true w).v O'
  rw [basis.rows,basis.rows,and_iff_right lx,and_iff_right rx,filter_tests,filter_tests]
  have test (j : N M) (jw : j < lo w) (bot : BottomIndex P z (lo (pred (look w j)))) :
      IU4102.row P.O (lo (pred (look w j))).v O ↔ IU4102.row P.O (lo (pred (look w j))).v O' := by
    obtain ⟨k,n,m,co⟩ := bot
    rw [oldRow_test P co,oldRow_test P co,and_iff_right lx,and_iff_right rx]
    by_cases both : M.mem k M.omega ∧ M.mem n M.omega
    · let i : N M := ⟨k,both.1⟩
      let t : N M := ⟨n,both.2⟩
      have lim := demanded_lt P jw (k:=i) (n:=t) co
      change RawTest (patch P.a z D (bottomRoster b)) z i.v t.v m ↔
        RawTest (patch P.a z D' (bottomRoster b')) z i.v t.v m
      rw [patched_bottom_test P.H za zv dr,patched_bottom_test P.H za zv dr']
      change m = (boardDigit b (IU823FO.S i) t).v ↔ m = (boardDigit b' (IU823FO.S i) t).v
      rw [(board_digit_eq_iff (IU823FO.S i) t).mpr (box _ lim.1 _ lim.2)]
    · exact ⟨fun v => (both (zero_test_typed zv l v)).elim,fun v => (both (zero_test_typed zv r' v)).elim⟩
  have each (j : N M) (jw : j < lo w) (bot : BottomIndex P z (lo (pred (look w j)))) :
      Test C O (look w j) ↔ Test C O' (look w j) := by
    unfold Test
    rw [basis.signed_rows,basis.signed_rows,and_iff_right lx,and_iff_right rx]
    unfold signed
    rw [test j jw bot]
  exact ⟨fun h j jt p => (each _ jt (p.mpr rfl)).mp (h j jt p),
    fun h j jt p => (each _ jt (p.mpr rfl)).mpr (h j jt p)⟩

private theorem word_agreement {p q : Real M} {n j : N M}
    (hp : IU4101Cantor.Fits q (IU4101Dictionary.node p n)) (h : j < n) :
    bit p j = bit q j := by
  have r : j < lo (IU4101Dictionary.node p n) := by simpa [IU4101Dictionary.node] using h
  exact ((IU4101Dictionary.node_fits p n) j r).trans (hp j r).symm

open IU4101PhysicalTopology IU4101FiniteBasis in
/-- A genuinely dense row of the physical raw product pulls back
    densely on the bottom-preserving good board. No topological
    assumption about the fixed positive-slot payloads is smuggled in:
    arbitrary internally finite board prefixes are preserved. -/
theorem physical_density (P : RawPlan M) {C B z G c S : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c)
    (density : ∀ j : N M, (∃ x, IU4102.row B j.v x) →
      ∃ x, IU4102.row B j.v x ∧ M.mem x S)
    {b a : M.obj} (good : goodBoard G b) (small : IU311Internal.Small M a) (al : M.sub a M.omega)
    (n : N M) : ∃ b', goodBoard G b' ∧ IU311Internal.cylinder M a n b b' ∧
      M.mem (physicalBoard P.a z c b') S := by
  obtain ⟨r,e,en⟩ := IU311Internal.finite_roster small
  obtain ⟨x₀,cx₀⟩ := chart.onto _ good.2
  have x₀x : M.mem x₀ P.X := (IU4103.typed chart.graph cx₀).1
  let b₀ : Real M := ⟨read M b (0 : N M).v,(M.power_spec _ _).mp (good.1.2 _ (0 : N M).ok)⟩
  have xb₀ : IU4102.val c x₀ b₀.v := cx₀
  obtain ⟨w,w₀,forces⟩ := chart.forward x₀ b₀ (IU4101Dictionary.node b₀ n) xb₀
    (IU4101Dictionary.node_fits b₀ n)
  let zdata := read M x₀ z
  let f := bottomRoster b
  have tf : ZeroRoster M f := (bottom_roster_actual b).1
  let y₀ := patch P.a z x₀ f
  have y₀X := (P.raw _).mpr (patch_raw P.H zv ((P.raw _).mp x₀x) tf)
  let v := filterWord P z false w
  let m := markWord P z b e r n
  have wV : IU4102.row B v.v x₀ := ((split_word P basis x₀x w).mp w₀).2
  have v₀ : IU4102.row B v.v y₀ :=
    (nonbottom_word_patch P basis zv x₀x tf w).mpr wV
  have m₀ : IU4102.row B m.v y₀ :=
    (marks_capture P basis za zv x₀x).mpr (fun _ _ _ _ _ => rfl)
  obtain ⟨y,pass,ys⟩ := density (joinWord v m) ⟨y₀,(basis.join _ _ _).mpr ⟨v₀,m₀⟩⟩
  obtain ⟨yV,yMark⟩ := (basis.join _ _ _).mp pass
  have yx : M.mem y P.X := by
    obtain ⟨_,memb,h⟩ := yV
    exact (IU4103.typed basis.basic.1 memb).2 _ h
  have yraw := (P.raw y).mp yx
  have F : ZeroRoster M (read M y z) := yraw.base _ _ (legal_read_old yraw.family za) zv
  let X' := patch P.a z y zdata
  have X'x : M.mem X' P.X :=
    (P.raw _).mpr (patch_raw P.H zv yraw (((P.raw _).mp x₀x).base _ _ (legal_read_old ((P.raw _).mp x₀x).family za) zv))
  have X'w : IU4102.row B w.v X' :=
    (patch_split_word P basis za zv yx x₀x w).mpr
      ⟨((split_word P basis x₀x w).mp w₀).1,yV⟩
  obtain ⟨p',pgr⟩ := IU4103.total chart.graph X'x
  let q : Real M := ⟨p',(M.power_spec _ _).mp (chart.real _ (IU4103.typed chart.graph pgr).2)⟩
  have qgr : IU4102.val c X' q.v := pgr
  obtain ⟨good',round⟩ := physical_board_assemble P.H chart qgr ((M.power_spec _ _).mpr q.sub) F
  let b' := assembleBoard q.v (read M y z)
  have rt : physicalBoard P.a z c b' = y := round.trans
    ((patch_twice P.H).trans (patch_id P.H yraw))
  have qfit := forces X' q qgr X'w
  refine ⟨b',good',?_,rt.symm ▸ ys⟩
  intro t ta j jn
  by_cases t0 : t = (0 : N M).v
  · subst t
    rw [assembled_zero _ _ ((M.power_spec _ _).mpr q.sub)]
    have e := word_agreement qfit jn
    change (if M.mem j.v (read M b (0 : N M).v) then (1 : N M) else 0) =
      (if M.mem j.v q.v then (1 : N M) else 0) at e
    by_cases a : M.mem j.v (read M b (0 : N M).v) <;> by_cases v : M.mem j.v q.v
    · exact ⟨fun _ => v,fun _ => a⟩
    · exact ((nz (M:=M)) (by simpa only [a,v,ite_true,ite_false] using e)).elim
    · exact ((nz (M:=M)) (by simpa only [a,v,ite_true,ite_false] using e.symm)).elim
    · exact ⟨fun h => (a h).elim,fun h => (v h).elim⟩
  · let t' : N M := ⟨t,al _ ta⟩
    obtain ⟨i,ir,h⟩ := (en.range t).mp ta
    let i' : N M := ⟨i,(IU311Internal.bounded_nat r i ir)⟩
    have st : asN M (read M e i) = t' := by
      rw [h]
      exact asN_v t'
    have markPhysical : IU4102.row B m.v (patch P.a z X' (bottomRoster b')) := by
      have g := decode_assembled P.H F ((M.power_spec _ _).mpr q.sub)
      change IU4102.row B m.v (patch P.a z X' (bottomRoster (assembleBoard q.v (read M y z))))
      rw [g]
      exact round ▸ rt.symm ▸ yMark
    have h' := (marks_capture P basis za zv X'x).mp markPhysical i' ir j jn ?_
    · exact ((board_digit_eq_iff t' j).mp (by simpa [i',asN_v,st] using h')).symm
    · exact fun e => t0 (congrArg N.v (st.symm.trans e))

open IU4101PhysicalTopology IU4101FiniteBasis in
/-- The split board action is continuous on the genuine good board:
    one internally finite rectangular mark suffices for every
    actual signed raw open neighborhood. -/
theorem physical_open (P : RawPlan M) {C B z G c U : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c)
    (opens : ∀ x, M.mem x U → ∃ w : N M, IU4102.row B w.v x ∧
      ∀ y, IU4102.row B w.v y → M.mem y U)
    {b : M.obj} (good : goodBoard G b)
    (hit : M.mem (physicalBoard P.a z c b) U) :
    ∃ n : N M, ∀ b', goodBoard G b' → IU311Internal.cylinder M n.v n b b' →
      M.mem (physicalBoard P.a z c b') U := by
  obtain ⟨x,xp⟩ := chart.onto _ good.2
  let p : Real M := ⟨read M b (0 : N M).v,(M.power_spec _ _).mp (good.1.2 _ (0 : N M).ok)⟩
  have xp' : IU4102.val c x p.v := xp
  have xX := (IU4103.typed chart.graph xp).1
  have br : backRead c p.v = x :=
    pick_spec ((val_iff _ _ _).mp xp') (fun _ v => chart.injective _ _ _ ((val_iff _ _ _).mpr v) xp')
  have eq : physicalBoard P.a z c b = patch P.a z x (bottomRoster b) := by
    unfold physicalBoard
    rw [br]
  obtain ⟨w,hw,all⟩ := opens _ hit
  rw [eq] at hw
  have raw := (P.raw x).mp xX
  have b0 := (bottom_roster_actual b).1
  have patX := (P.raw _).mpr (patch_raw P.H zv raw b0)
  obtain ⟨bot,tail⟩ := (split_word P basis patX w).mp hw
  have xt := (nonbottom_word_patch P basis zv xX b0 w).mp tail
  obtain ⟨v,vp,vraw⟩ := chart.backward x p (filterWord P z false w) xp' xt
  let n := IU823FO.S (cp (window P z w) (lo v))
  have wb : window P z w < n := ltS.mpr (cpL _ _)
  have vb : lo v < n := ltS.mpr (cpR _ _)
  refine ⟨n,fun b' good' box => ?_⟩
  obtain ⟨y,yp⟩ := chart.onto _ good'.2
  let q : Real M := ⟨read M b' (0 : N M).v,(M.power_spec _ _).mp (good'.1.2 _ (0 : N M).ok)⟩
  have yp' : IU4102.val c y q.v := yp
  have yX := (IU4103.typed chart.graph yp).1
  have br' : backRead c q.v = y :=
    pick_spec ((val_iff _ _ _).mp yp') (fun _ v => chart.injective _ _ _ ((val_iff _ _ _).mpr v) yp')
  have eq' : physicalBoard P.a z c b' = patch P.a z y (bottomRoster b') := by
    unfold physicalBoard
    rw [br']
  have qfit : IU4101Cantor.Fits q v := by
    intro j jv
    have n0 : M.mem (0 : N M).v n.v := IU823FO.llt (zle _) wb
    have h := box _ n0 j (IU823FO.trans jv vb)
    have e := (board_digit_eq_iff 0 j).mpr h
    unfold boardDigit at e
    change bit (view M p.v) j = bit (view M q.v) j at e
    rw [view_eq,view_eq] at e
    exact e.symm.trans (vp j jv)
  have yt := vraw y q yp' qfit
  have tail' := (nonbottom_word_patch P basis zv yX (bottom_roster_actual b').1 w).mpr yt
  have box0 : IU311Internal.cylinder M (window P z w).v (window P z w) b b' :=
    fun k kw j jw => box k (IU823FO.trans
      (show (⟨k,IU311Internal.bounded_nat (window P z w) k kw⟩ : N M) < window P z w from kw) wb)
      j (IU823FO.trans jw wb)
  have bot' := (board_determines_bottom_word P basis za zv xX yX w box0).mp bot
  rw [eq']
  have gy : M.mem (patch P.a z y (bottomRoster b')) P.X :=
    (P.raw _).mpr (patch_raw P.H zv ((P.raw _).mp yX) (bottom_roster_actual b').1)
  exact all _ ((split_word P (z:=z) basis gy w).mpr ⟨bot',tail'⟩)

private theorem array_of_graph {b : M.obj}
    (g : IU4102.graph b (IU4102.el M.omega) (IU4102.el (IU311Internal.Cantor M))) :
    IU311Internal.ArrayOn M M.omega b := by
  refine ⟨?_,?_⟩
  · intro t
    constructor
    · intro h
      obtain ⟨i,y,iw,_,p⟩ := g.1 t h
      exact ⟨i,iw,(pair_iff _ _ _).mp p |>.trans
        (congrArg (M.ordered i) (read_old g ⟨t,h,p⟩).symm)⟩
    · rintro ⟨i,iw,rfl⟩
      exact (val_iff _ _ _).mp (legal_read_old g iw)
  · exact fun i iw => (IU4103.typed g (legal_read_old g iw)).2

theorem good_board_dense {G b a : M.obj} (dense : DenseChart G)
    (real : M.sub G (IU311Internal.Cantor M))
    (b0 : IU311Internal.ArrayOn M M.omega b) (a0 : M.sub a M.omega)
    (n : N M) :
    ∃ b', goodBoard G b' ∧ IU311Internal.cylinder M a n b b' := by
  let p : Real M := ⟨read M b (0 : N M).v,(M.power_spec _ _).mp (b0.2 _ (0 : N M).ok)⟩
  obtain ⟨q,qp,qG⟩ := dense (IU4101Dictionary.node p n)
  let f := fun i : M.obj => if i = (0 : N M).v then q.v else read M b i
  have fo : V (base M) f :=
    V.ite ((V.root M).eq (V.const (0 : N M).v)) (V.const q.v) ((V.const b).rd (V.root M))
  obtain ⟨g,e⟩ := built_graph M.omega (P:=IU4102.el (IU311Internal.Cantor M)) fo (fun i iw => by
    unfold f
    split
    · exact real _ qG
    · exact b0.2 _ iw)
  let b' := graphSet M.omega f
  have rd (i : M.obj) (iw : M.mem i M.omega) : read M b' i = f i :=
    read_old g ((e _ _).mpr ⟨iw,rfl⟩)
  refine ⟨b',⟨array_of_graph g,?_⟩,?_⟩
  · rw [rd _ (0 : N M).ok]
    simpa only [f,ite_true] using qG
  · intro i ia j jn
    rw [rd _ (a0 _ ia)]
    unfold f
    by_cases t : i = (0 : N M).v
    · subst i
      rw [ite_eq_left rfl]
      change M.mem j.v p.v ↔ M.mem j.v q.v
      change (M.mem j.v (read M b (0 : N M).v) ↔ M.mem j.v q.v)
      apply (board_digit_eq_iff (b':=b') (0 : N M) j).mp ?_ |>.trans ?_
      · unfold boardDigit
        rw [rd _ (0 : N M).ok]
        change bit (view M p.v) j = bit (view M (if (0 : N M).v = (0 : N M).v then q.v else _)) j
        rw [ite_eq_left rfl,view_eq,view_eq]
        exact word_agreement qp jn
      · rw [rd _ (0 : N M).ok,show f (0 : N M).v = q.v from ite_eq_left rfl]
    · rw [ite_eq_right t]

def BoardOpen (a z G c S b : M.obj) :=
  ∃ base' : M.obj, IU311Internal.ArrayOn M M.omega base' ∧
    ∃ n : N M, IU311Internal.cylinder M n.v n base' b ∧
      ∀ y, goodBoard G y → IU311Internal.cylinder M n.v n base' y →
        M.mem (physicalBoard a z c y) S

def boardOpenSet (a z G c S : M.obj) :=
  IU311Internal.cut M (IU311Internal.Boards M M.omega) (BoardOpen a z G c S)

theorem good_board_code {G b : Γ → M.obj} (dG : V A G) (db : V A b) :
    D A (fun t => goodBoard (G t) (b t)) :=
  (IU311Internal.dArray (V.const M.omega) db).and
    ((db.rd (V.const (0 : N M).v)).mem dG)

theorem board_open_code {a z G c S b : Γ → M.obj}
    (da : V A a) (dz : V A z) (dG : V A G) (dc : V A c) (dS : V A S) (db : V A b) :
    D A (fun t => BoardOpen (a t) (z t) (G t) (c t) (S t) (b t)) := by
  apply D.ex
  let r := V.last A
  apply D.and (IU311Internal.dArray (V.const M.omega) r)
  apply D.exN
  let n := Num.norm (V.last A.up)
  apply D.and (IU311Internal.dCyl n.v n r.up db.up.up)
  apply D.all
  let y := V.last A.up.up
  exact (good_board_code dG.up.up.up y).imp
    ((IU311Internal.dCyl n.up.v n.up r.up.up y).imp
      ((physical_board_code da.up.up.up dz.up.up.up dc.up.up.up y).mem dS.up.up.up))

theorem board_open_set_code {a z G c S : Γ → M.obj}
    (da : V A a) (dz : V A z) (dG : V A G) (dc : V A c) (dS : V A S) :
    V A (fun t => boardOpenSet (a t) (z t) (G t) (c t) (S t)) :=
  IU311Internal.vCut (V.const (IU311Internal.Boards M M.omega))
    (board_open_code da.up dz.up dG.up dc.up dS.up (V.last A))

theorem board_open_set_spec (a z G c S b : M.obj) :
    M.mem b (boardOpenSet a z G c S) ↔ IU311Internal.ArrayOn M M.omega b ∧ BoardOpen a z G c S b := by
  unfold boardOpenSet
  rw [IU311Internal.mem_cut _ (board_open_code (V.const a) (V.const z) (V.const G)
    (V.const c) (V.const S) (V.root M)),IU311Internal.mem_boards]

theorem opened_board (a z G c S : M.obj) :
    IU311Internal.OpenRel M M.omega M.empty (boardOpenSet a z G c S) := by
  intro x _ hx
  obtain ⟨_,b,b0,n,nb,h⟩ := (board_open_set_spec _ _ _ _ _ _).mp hx
  refine ⟨n.v,IU311Internal.small_nat n,IU311Internal.bounded_nat n,n,fun y hy step => ?_⟩
  exact (board_open_set_spec _ _ _ _ _ _).mpr ⟨hy.1,b,b0,
    n,fun j jt k kn => (nb j jt k kn).trans (step j jt k kn),h⟩

open IU4101PhysicalTopology IU4101FiniteBasis in
theorem board_open_represents (P : RawPlan M) {C B z G c S b : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z) (chart : Chart P.X B G c)
    (openS : ∀ x, M.mem x S → ∃ w : N M, IU4102.row B w.v x ∧
      ∀ y, IU4102.row B w.v y → M.mem y S)
    (h : goodBoard G b) :
    M.mem b (boardOpenSet P.a z G c S) ↔ M.mem (physicalBoard P.a z c b) S := by
  constructor
  · intro k
    obtain ⟨_,p,_,n,s,r⟩ := (board_open_set_spec _ _ _ _ _ _).mp k
    exact r b h s
  · intro k
    obtain ⟨n,step⟩ := physical_open P basis za zv chart openS h k
    exact (board_open_set_spec _ _ _ _ _ _).mpr ⟨h.1,b,h.1,n,fun _ _ _ _ => Iff.rfl,step⟩

open IU4101PhysicalTopology IU4101FiniteBasis in
theorem dense_board (P : RawPlan M) {C B z G c S : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z) (chart : Chart P.X B G c)
    (dense : DenseChart G)
    (openS : ∀ x, M.mem x S → ∃ w : N M, IU4102.row B w.v x ∧
      ∀ y, IU4102.row B w.v y → M.mem y S)
    (density : ∀ j : N M, (∃ x, IU4102.row B j.v x) →
      ∃ x, IU4102.row B j.v x ∧ M.mem x S) :
    IU311Internal.DenseRel M M.omega M.empty (boardOpenSet P.a z G c S) := by
  intro x hx a small sub n
  obtain ⟨y,yq,xy⟩ := good_board_dense dense chart.real hx.1 sub n
  obtain ⟨z',zq,yz,p⟩ := physical_density P basis za zv chart density yq small sub n
  exact ⟨z',⟨zq.1,fun j e => (M.empty_spec _ e).elim⟩,
    fun j a k b => (xy j a k b).trans (yz j a k b),
    (board_open_represents P basis za zv chart openS zq).mpr p⟩

private theorem read_row {d U x j : M.obj} {P : M.obj → Prop}
    (g : IU4102.graph U (IU4102.el d) P) (h : M.mem j d) :
    M.mem x (read M U j) ↔ IU4102.row U j x := by
  have v := legal_read_old g h
  refine ⟨fun l => ⟨_,v,l⟩,?_⟩
  rintro ⟨y,e,m⟩
  exact IU4103.unique g e v ▸ m

open IU4101PhysicalTopology IU4101FiniteBasis in
/-- Transport the entire actual signed raw Core into a coded dense
    open bank on the countable ambient Cantor board. On every good
    board the passage predicate is exactly membership in the given
    physical D, not a topologically weakened surrogate. -/
theorem actual_board_tests (P : RawPlan M) {C B z G c D : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G) (core : IU4101.Core M.omega P.X B D) :
    ∃ Q, IU311Internal.Tests M M.omega M.empty Q ∧
      ∀ b, goodBoard G b →
        (IU311Internal.Pass M Q b ↔ M.mem (physicalBoard P.a z c b) D) := by
  obtain ⟨_,U,g,opens,all⟩ := core
  obtain ⟨Q,gQ,eQ⟩ := IU311Internal.map_exists M.omega
    (board_open_set_code (V.const P.a) (V.const z) (V.const G) (V.const c)
      ((V.const U).rd (V.root M)))
  have rd (i : N M) : read M Q i.v = boardOpenSet P.a z G c (read M U i.v) := eQ i.v i.ok
  have openRow (i : N M) : ∀ x, M.mem x (read M U i.v) →
      ∃ w : N M, IU4102.row B w.v x ∧
        ∀ y, IU4102.row B w.v y → M.mem y (read M U i.v) := by
    intro x hx
    obtain ⟨w,ww,wx,h⟩ := (opens i.v i.ok).1 x ((read_row g i.ok).mp hx)
    exact ⟨⟨w,ww⟩,wx,fun y wy => (read_row g i.ok).mpr (h _ wy)⟩
  have denseRow (i w : N M) (ex : ∃ x, IU4102.row B w.v x) :
      ∃ x, IU4102.row B w.v x ∧ M.mem x (read M U i.v) := by
    obtain ⟨x,wx,ux⟩ := (opens i.v i.ok).2 w.v w.ok ex
    exact ⟨x,wx,(read_row g i.ok).mpr ux⟩
  refine ⟨Q,⟨gQ,fun i => ?_⟩,fun b hb => ?_⟩
  · rw [rd]
    exact ⟨opened_board _ _ _ _ _,dense_board P basis za zv chart dense (openRow i) (denseRow i)⟩
  · have hx := physical_board_X P.H zv P.raw chart hb
    let x := physicalBoard P.a z c b
    change IU311Internal.Pass M Q b ↔ x ∈ D
    have hx' : x ∈ P.X := hx
    rw [all,and_iff_right hx']
    constructor
    · intro p n nw
      let k : N M := ⟨n,nw⟩
      have hit := p k
      rw [rd] at hit
      exact (read_row g nw).mp ((board_open_represents P basis za zv chart (openRow k) hb).mp hit)
    · intro p n
      rw [rd]
      exact (board_open_represents P basis za zv chart (openRow n) hb).mpr
        ((read_row g n.ok).mpr (p n.v n.ok))

open IU4101PhysicalTopology IU4101FiniteBasis in
/-- The exact physical good-payload pools for arbitrary printed signed
    Core: one countable dense disjoint Cantor bank and good sections
    for every finite injective prescribed bottom board, obtained
    through the existing genuine CE finite-word extension donor. -/
theorem actual_pool_on_physical_core (P : RawPlan M) {C B z G c D : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (zv : IU4102.void z)
    (chart : Chart P.X B G c) (dense : DenseChart G) (core : IU4101.Core M.omega P.X B D) :
    ∃ Q s K P₀ f, IU311Internal.Tests M M.omega M.empty Q ∧
      IU311Internal.GenericRawPool M (IU311Internal.boardTable M
        (IU311Internal.projectionTable M M.omega s Q)) P₀ K f ∧
      IU311Internal.RawGoodSections M M.omega Q P₀ ∧
      ∀ b, goodBoard G b →
        (IU311Internal.Pass M Q b ↔ M.mem (physicalBoard P.a z c b) D) := by
  obtain ⟨Q,tq,cross⟩ := actual_board_tests P basis za zv chart dense core
  obtain ⟨s,gs,es⟩ := IU311Internal.map_exists M.omega (V.root M)
  have inj : IU311Internal.Injects M M.omega s :=
    fun i j iw jw eq => (es i iw).symm.trans (eq.trans (es j jw))
  have num : ∀ i, M.mem i M.omega → M.mem (read M s i) M.omega :=
    fun i iw => (es i iw).symm ▸ iw
  obtain ⟨p,K,f,pool,sec⟩ := IU311Internal.actual_raw_good_sections inj num tq
  exact ⟨Q,s,K,p,f,tq,pool,sec,cross⟩

end IU4101BottomBoard
