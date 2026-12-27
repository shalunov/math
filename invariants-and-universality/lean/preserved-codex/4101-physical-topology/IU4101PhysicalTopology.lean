import IU4101RawPayload

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift Classical
open IU4101RawCoordinates IU4101InternalEnumeration IU4101RawPayload IU4101SignedBasis
open IU4101FiniteBasis IU4101DenseMixed IU4102.Native
noncomputable section
namespace IU4101PhysicalTopology
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 12000000
set_option maxRecDepth 9000

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

structure RawPlan (M : Model.{u}) where
  a : M.obj
  X : M.obj
  I : M.obj
  J : M.obj
  S : M.obj
  z : M.obj
  u : M.obj
  v : M.obj
  t : M.obj
  O : M.obj
  B : M.obj
  L : M.obj
  H : IU4102.ZF M.obj
  hw : IU4102.omega M.omega
  index : IU4102.graph I (IU4102.el a) (IU4102.el M.omega)
  one : ∀ x y q, IU4102.val I x q → IU4102.val I y q → x = y
  raw : ∀ D, M.mem D X ↔ RawAddressData M.omega a D
  old : IU4101.Basic M.omega X O
  places : CoordinatePlan M.omega a J S z u v t
  old_rows : ∀ j U, IU4102.val O j U ↔ M.mem j M.omega ∧
    IndexedRawCylinder X J S z u v t j U
  classes : ∀ n : N M, (M.mem n.v B ↔ BinaryClass a I n) ∧ (M.mem n.v L ↔ LimitClass a I n)
  bi : Unbounded B

def HasPaths (P : RawPlan M) := ∃ i, M.mem i P.a ∧ IU4102.lim i

def readCoord (P : RawPlan M) (j i k n m : M.obj) :=
  CoordinateRead P.J P.S P.z P.u P.v P.t j i k n m

theorem oldRow_test (P : RawPlan M) {j : N M} {i k n m : M.obj}
    (c : readCoord P j.v i k n m) (D : M.obj) :
    IU4102.row P.O j.v D ↔ M.mem D P.X ∧ RawTest D i k n m := by
  obtain ⟨Z,h⟩ := rawCylinderExists P.H P.X i k n m
  have cZ := (h Z).mpr rfl
  have jZ := (P.old_rows _ _).mpr ⟨j.ok,.inl ⟨i,k,n,m,c,cZ⟩⟩
  refine ⟨?_,fun u => ⟨Z,jZ,(cZ D).mpr u⟩⟩
  rintro ⟨Y,jY,d⟩
  have e := IU4103.unique P.old.1 jY jZ
  exact (cZ D).mp (e ▸ d)

theorem oldRow_blank (P : RawPlan M) (j : N M)
    (c : ¬ ∃ i k n m, readCoord P j.v i k n m) (D : M.obj) :
    IU4102.row P.O j.v D ↔ M.mem D P.X := by
  have jX := (P.old_rows _ _).mpr ⟨j.ok,.inr ⟨c,rfl⟩⟩
  refine ⟨?_,fun h => ⟨P.X,jX,h⟩⟩
  rintro ⟨U,jU,d⟩
  exact (IU4103.unique P.old.1 jU jX) ▸ d

private theorem test_typed (P : RawPlan M) {D i k n m : M.obj} (dx : M.mem D P.X)
    (e : RawTest D i k n m) :
    M.mem k M.omega ∧ M.mem n M.omega ∧
      ((IU4102.void i ∨ IU4102.lim i) → M.mem m M.omega) := by
  have d := (P.raw _).mp dx
  obtain ⟨F,y,df,fy,(⟨z|l,t⟩|⟨⟨j,s⟩,t⟩)⟩ := e
  · have g := d.base i F df z
    have g' := (IU4103.typed g fy).2
    have h := IU4103.typed g' t
    exact ⟨(IU4103.typed g fy).1,h.1,fun _ => bitsInsideOmega P.H P.hw h.2⟩
  · have g := d.limit i F df l
    have g' := (IU4103.typed g fy).2
    have h := IU4103.typed g' t
    exact ⟨(IU4103.typed g fy).1,h.1,fun _ => h.2⟩
  · have g := d.successor i j F df s
    exact ⟨(IU4103.typed g fy).1,(IU4103.typed g fy).2 n t,fun h =>
      h.elim (fun v => (v j ((s j).mpr (.inr rfl))).elim) (fun l => (l.2 ⟨j,s⟩).elim)⟩

private theorem nil_case (P : RawPlan M) {D i k n m : M.obj} (dx : M.mem D P.X)
    (s : ∃ j, IU4102.succ j i) (ki : M.mem k M.omega) :
    RawTest D i k n m ↔ RawTest D i k n (0 : N M).v := by
  obtain ⟨j,s⟩ := s
  have d := (P.raw _).mp dx
  have ia : M.mem i P.a → _ := fun h => IU4103.total d.family h
  by_cases l : M.mem i P.a
  · obtain ⟨f,g⟩ := ia l
    obtain ⟨v,w⟩ := IU4103.total (d.successor i j f g s) ki
    exact (rawTestBit d g w s).trans (rawTestBit d g w s).symm
  · exact ⟨fun ⟨f,_,g,_⟩ => (l (IU4103.typed d.family g).1).elim,
      fun ⟨f,_,g,_⟩ => (l (IU4103.typed d.family g).1).elim⟩

def Agree (P : RawPlan M) (mixed : Prop) (x y : M.obj) (n : N M) :=
  (mixed → MovesAgree (naturalPayload x P.I P.L) (naturalPayload y P.I P.L) n) ∧
    IU4101Cantor.Agree (binaryPayload x P.I P.B) (binaryPayload y P.I P.B) n

theorem agree_code (P : RawPlan M) (mixed : Prop) {x y : Γ → M.obj}
    (dx : V A x) (dy : V A y) {n : Γ → N M} (dn : Num A n) :
    D A (fun t => Agree P mixed (x t) (y t) (n t)) := by
  apply D.and
  · apply D.imp
    · let p := IU823FO.D.no A
      by_cases h : mixed
      · exact p.neg.congr (fun _ => by simp [h])
      · exact p.congr (fun _ => by simp [h])
    apply D.allN
    let i := Num.norm (V.last A)
    exact (i.lt dn.up).imp
      (((natural_payload_code dx.up (V.const P.I) (V.const P.L)).call i).eq
       ((natural_payload_code dy.up (V.const P.I) (V.const P.L)).call i))
  · exact IU4101Cantor.agree_def (binary_payload_code dx (V.const P.I) (V.const P.B))
      (binary_payload_code dy (V.const P.I) (V.const P.B)) dn

theorem agree_mono (P : RawPlan M) (mixed : Prop) {x y : M.obj} {n m : N M}
    (h : n ≤ m) (g : Agree P mixed x y m) : Agree P mixed x y n :=
  ⟨fun e i hi => g.1 e i (tll hi h),fun i hi => g.2 i (tll hi h)⟩

/-- Any single old indexed coordinate test is decided by a finite
    initial piece of the physical streams. The default old X test and
    out-of-domain natural names are handled exactly. -/
theorem single_control (P : RawPlan M) (mixed : Prop) (mW : HasPaths P → mixed)
    (hL : HasPaths P → Unbounded P.L) (j : N M) :
    ∃ k : N M, ∀ x y, M.mem x P.X → M.mem y P.X → Agree P mixed x y k →
      (IU4102.row P.O j.v x ↔ IU4102.row P.O j.v y) := by
  by_cases h : ∃ i k n m, readCoord P j.v i k n m
  · obtain ⟨i,k,n,m,c⟩ := h
    by_cases ia : M.mem i P.a
    · by_cases typed : M.mem k M.omega ∧ M.mem n M.omega
      · let k' : N M := ⟨k,typed.1⟩
        let n' : N M := ⟨n,typed.2⟩
        obtain ⟨u,v⟩ := IU4103.total P.index ia
        let r : N M := ⟨u,(IU4103.typed P.index v).2⟩
        have ⟨bc,lc⟩ := coordinate_class_at (r:=r) (k:=k') (n:=n') P.one ia v
        by_cases il : IU4102.lim i
        · by_cases mo : M.mem m M.omega
          · let m' : N M := ⟨m,mo⟩
            have paths : HasPaths P := ⟨i,ia,il⟩
            obtain ⟨v',ev⟩ := enum_onto (hL paths) ((P.classes _).2.mpr (lc.mpr il))
            refine ⟨IU823FO.S v',fun x y hx hy a => ?_⟩
            have e := a.1 (mW paths) v' (next v')
            change digit x P.I (enum P.L v') = digit y P.I (enum P.L v') at e
            rw [ev] at e
            have ax := raw_readback (r:=r) (k:=k') (n:=n') (m:=m') P.H P.hw ((P.raw _).mp hx) P.one ia v
            have ay := raw_readback (r:=r) (k:=k') (n:=n') (m:=m') P.H P.hw ((P.raw _).mp hy) P.one ia v
            rw [oldRow_test P c,oldRow_test P c,and_iff_right hx,and_iff_right hy,ax.2.2 il,ay.2.2 il,e]
          · refine ⟨0,fun x y hx hy _ => ?_⟩
            rw [oldRow_test P c,oldRow_test P c,and_iff_right hx,and_iff_right hy]
            exact ⟨fun e => (mo ((test_typed P hx e).2.2 (.inr il))).elim,
              fun e => (mo ((test_typed P hy e).2.2 (.inr il))).elim⟩
        · obtain ⟨v',ev⟩ := enum_onto P.bi ((P.classes _).1.mpr (bc.mpr il))
          refine ⟨IU823FO.S v',fun x y hx hy a => ?_⟩
          have e := a.2 v' (next v')
          rw [binary_payload_bit,binary_payload_bit,ev] at e
          by_cases iz : IU4102.void i
          · by_cases mo : M.mem m M.omega
            · let m' : N M := ⟨m,mo⟩
              have ax := raw_readback (r:=r) (k:=k') (n:=n') (m:=m') P.H P.hw ((P.raw _).mp hx) P.one ia v
              have ay := raw_readback (r:=r) (k:=k') (n:=n') (m:=m') P.H P.hw ((P.raw _).mp hy) P.one ia v
              rw [oldRow_test P c,oldRow_test P c,and_iff_right hx,and_iff_right hy,ax.1 iz,ay.1 iz,e]
            · rw [oldRow_test P c,oldRow_test P c,and_iff_right hx,and_iff_right hy]
              exact ⟨fun d => (mo ((test_typed P hx d).2.2 (.inl iz))).elim,
                fun d => (mo ((test_typed P hy d).2.2 (.inl iz))).elim⟩
          · have s : ∃ t, IU4102.succ t i := Classical.byContradiction (fun h => il ⟨iz,h⟩)
            have ax := raw_readback (r:=r) (k:=k') (n:=n') (m:=(0 : N M)) P.H P.hw ((P.raw _).mp hx) P.one ia v
            have ay := raw_readback (r:=r) (k:=k') (n:=n') (m:=(0 : N M)) P.H P.hw ((P.raw _).mp hy) P.one ia v
            rw [oldRow_test P c,oldRow_test P c,and_iff_right hx,and_iff_right hy,
              nil_case P hx s typed.1,nil_case P hy s typed.1,ax.2.1 s,ay.2.1 s,e]
      · refine ⟨0,fun x y hx hy _ => ?_⟩
        rw [oldRow_test P c,oldRow_test P c,and_iff_right hx,and_iff_right hy]
        exact ⟨fun e => let ⟨k,n,_⟩ := test_typed P hx e; (typed ⟨k,n⟩).elim,
          fun e => let ⟨k,n,_⟩ := test_typed P hy e; (typed ⟨k,n⟩).elim⟩
    · refine ⟨0,fun x y hx hy _ => ?_⟩
      rw [oldRow_test P c,oldRow_test P c,and_iff_right hx,and_iff_right hy]
      exact ⟨fun ⟨f,_,v,_⟩ => (ia (IU4103.typed ((P.raw x).mp hx).family v).1).elim,
        fun ⟨f,_,v,_⟩ => (ia (IU4103.typed ((P.raw y).mp hy).family v).1).elim⟩
  · exact ⟨0,fun x y hx hy _ => (oldRow_blank P j h x).trans
      ((iff_of_true hx hy).trans (oldRow_blank P j h y).symm)⟩


private theorem rowCode {B k x : Γ → M.obj} (db : V A B) (dk : V A k) (dx : V A x) :
    D A (fun a => IU4102.row (B a) (k a) (x a)) := by
  apply D.congr (q:=fun a => IU4102.row (B a) (k a) (x a)) (p:=fun a =>
    ∃ U, M.atPair (B a) (k a) U ∧ M.mem (x a) U)
  · apply D.ex
    exact (((dk.up).ord (V.last A)).mem db.up).and (dx.up.mem (V.last A))
  · intro a
    unfold IU4102.row
    exact exists_congr fun U => and_congr_left' (val_iff _ _ _).symm

def Controls (P : RawPlan M) (mixed : Prop) (i n : N M) :=
  ∀ x y, M.mem x P.X → M.mem y P.X → Agree P mixed x y n →
    (IU4102.row P.O i.v x ↔ IU4102.row P.O i.v y)

theorem controls_code (P : RawPlan M) (mixed : Prop) {i n : Γ → N M} (di : Num A i) (dn : Num A n) :
    D A (fun a => Controls P mixed (i a) (n a)) := by
  apply D.all
  apply D.all
  let x := (V.last A).up
  let y := V.last A.up
  exact (x.mem (V.const P.X)).imp ((y.mem (V.const P.X)).imp
    ((agree_code P mixed x y dn.up.up).imp
      ((rowCode (V.const P.O) di.up.up.v x).iff (rowCode (V.const P.O) di.up.up.v y))))

def bound (P : RawPlan M) (mixed : Prop) (i : N M) :=
  pick 0 (IU823FO.Machine.Smallest (Controls P mixed i))

theorem bound_code (P : RawPlan M) (mixed : Prop) {i : Γ → N M} (di : Num A i) :
    Num A (fun a => bound P mixed (i a)) := by
  unfold bound IU823FO.Machine.Smallest
  apply Num.pick
  let j := Num.norm (V.last A)
  let k := Num.norm (V.last A.up)
  exact (controls_code P mixed di.up j).and
    (D.allN ((k.lt j.up).imp (controls_code P mixed di.up.up k).neg))

theorem bound_spec (P : RawPlan M) (mixed : Prop)
    (mW : HasPaths P → mixed) (hL : HasPaths P → Unbounded P.L) (i : N M) :
    Controls P mixed i (bound P mixed i) := by
  obtain ⟨n,hn⟩ := IU823FO.Machine.least (P:=Controls P mixed i)
    (controls_code P mixed (Num.const i) (Num.norm (V.root M))) (single_control P mixed mW hL i)
  have e : bound P mixed i = n := pick_spec hn (fun _ h => h.eq hn)
  exact e.symm ▸ hn.1

structure Refined (P : RawPlan M) (C R : M.obj) : Prop where
  signed_rows : ∀ k : N M, ∀ x, IU4102.row C k.v x ↔ M.mem x P.X ∧ signed P.O x k
  rows : ∀ w : N M, ∀ x, IU4102.row R w.v x ↔ M.mem x P.X ∧ AllTests C x w
  single : ∀ i : N M, ∀ x,
    (IU4102.row R (singleWord (positiveCode i)).v x ↔ IU4102.row P.O i.v x) ∧
    (IU4102.row R (singleWord (negativeCode i)).v x ↔ M.mem x P.X ∧ ¬ IU4102.row P.O i.v x)
  join : ∀ u v : N M, ∀ x, IU4102.row R (joinWord u v).v x ↔
    IU4102.row R u.v x ∧ IU4102.row R v.v x
  basic : IU4101.Basic M.omega P.X R

theorem actual_refined (P : RawPlan M) : ∃ C R, Refined P C R := by
  obtain ⟨C,R,_,b,c,r,s,j⟩ := actual_signed_finite_basis P.old
  exact ⟨C,R,c,r,s,j,b⟩

/-- A whole internally finite word of signed raw tests is controlled
    by one bounded initial segment of the actual payload streams. -/
theorem finite_control (P : RawPlan M) {C R : M.obj} (basis : Refined P C R)
    (mixed : Prop) (mW : HasPaths P → mixed) (hL : HasPaths P → Unbounded P.L) (w : N M) :
    ∃ n : N M, ∀ x y, M.mem x P.X → M.mem y P.X → Agree P mixed x y n →
      (IU4102.row R w.v x ↔ IU4102.row R w.v y) := by
  let f : Fn M := fun i => bound P mixed (lo (pred (look w i)))
  let i := Num.norm (V.root M)
  obtain ⟨n,hn⟩ := prefix_bounded (f:=f)
    (graph_exists (bound_code P mixed ((Num.const w).look i).pred.lo)) (lo w)
  refine ⟨n,fun x y hx hy a => ?_⟩
  rw [basis.rows,basis.rows,and_iff_right hx,and_iff_right hy]
  unfold AllTests Test
  apply forall_congr'
  intro j
  have e {j : N M} (hj : j < lo w) :
      IU4102.row C (pred (look w j)).v x ↔ IU4102.row C (pred (look w j)).v y := by
    rw [basis.signed_rows,basis.signed_rows,and_iff_right hx,and_iff_right hy]
    have k := bound_spec P mixed mW hL (lo (pred (look w j))) x y hx hy
      (agree_mono P mixed (le_of_lt (hn j hj)) a)
    unfold signed
    split <;> first | exact k | exact not_congr k
  exact imp_congr_right (fun hj => imp_congr_right (fun _ => e hj))



theorem force_natural (P : RawPlan M) {C R : M.obj} (basis : Refined P C R)
    (l : Unbounded P.L) {x : M.obj} (hx : M.mem x P.X) (n : N M) :
    ∃ w : N M, IU4102.row R w.v x ∧
      ∀ y, IU4102.row R w.v y → naturalPayload x P.I P.L n = naturalPayload y P.I P.L n := by
  obtain ⟨i,ia,ir,il⟩ := (P.classes _).2.mp (enum_mem l n)
  let p := enum P.L n
  let r := lo p
  let k := lo (hi p)
  let u := hi (hi p)
  have ep : coord r k u = p := by unfold coord; rw [pair_split,pair_split]
  let m := naturalPayload x P.I P.L n
  obtain ⟨j,jw,c⟩ := P.places.onto i k.v u.v m.v ia k.ok u.ok m.ok
  let j' : N M := ⟨j,jw⟩
  let w := singleWord (positiveCode j')
  have eq (D : M.obj) (h : M.mem D P.X) :
      IU4102.row P.O j D ↔ naturalPayload D P.I P.L n = m := by
    have q := raw_readback (r:=r) (k:=k) (n:=u) (m:=m) P.H P.hw ((P.raw _).mp h) P.one ia ir
    rw [oldRow_test P (j:=j') c,and_iff_right h,q.2.2 il,ep]
    exact ⟨N.ext,congrArg N.v⟩
  refine ⟨w,(basis.single j' x).1.mpr ((eq _ hx).mpr rfl),fun y wy => ?_⟩
  exact ((eq y ((basis.rows _ _).mp wy).1).mp ((basis.single j' y).1.mp wy)).symm

theorem force_binary (P : RawPlan M) {C R : M.obj} (basis : Refined P C R)
    {x : M.obj} (hx : M.mem x P.X) (n : N M) :
    ∃ w : N M, IU4102.row R w.v x ∧
      ∀ y, IU4102.row R w.v y → bit (binaryPayload x P.I P.B) n = bit (binaryPayload y P.I P.B) n := by
  obtain ⟨i,ia,ir,il⟩ := (P.classes _).1.mp (enum_mem P.bi n)
  let p := enum P.B n
  let r := lo p
  let k := lo (hi p)
  let u := hi (hi p)
  have ep : coord r k u = p := by unfold coord; rw [pair_split,pair_split]
  by_cases z : IU4102.void i
  · let m := bit (binaryPayload x P.I P.B) n
    obtain ⟨j,jw,c⟩ := P.places.onto i k.v u.v m.v ia k.ok u.ok m.ok
    let j' : N M := ⟨j,jw⟩
    let w := singleWord (positiveCode j')
    have eq (D : M.obj) (h : M.mem D P.X) :
        IU4102.row P.O j D ↔ bit (binaryPayload D P.I P.B) n = m := by
      have q := raw_readback (r:=r) (k:=k) (n:=u) (m:=m) P.H P.hw ((P.raw _).mp h) P.one ia ir
      rw [oldRow_test P (j:=j') c,and_iff_right h,q.1 z,ep,binary_payload_bit]
      exact ⟨N.ext,congrArg N.v⟩
    exact ⟨w,(basis.single j' x).1.mpr ((eq _ hx).mpr rfl),fun y wy =>
      ((eq y ((basis.rows _ _).mp wy).1).mp ((basis.single j' _).1.mp wy)).symm⟩
  · have s : ∃ t, IU4102.succ t i := Classical.byContradiction (fun h => il ⟨z,h⟩)
    obtain ⟨j,jw,c⟩ := P.places.onto i k.v u.v (0 : N M).v ia k.ok u.ok (0 : N M).ok
    let j' : N M := ⟨j,jw⟩
    have eq (D : M.obj) (h : M.mem D P.X) :
        IU4102.row P.O j D ↔ bit (binaryPayload D P.I P.B) n = 1 := by
      have q := raw_readback (r:=r) (k:=k) (n:=u) (m:=(0 : N M)) P.H P.hw
        ((P.raw _).mp h) P.one ia ir
      rw [oldRow_test P (j:=j') c,and_iff_right h,q.2.1 s,ep,binary_payload_bit]
    by_cases on : IU4102.row P.O j x
    · exact ⟨singleWord (positiveCode j'),(basis.single j' x).1.mpr on,fun y wy =>
        ((eq x hx).mp on).trans ((eq y ((basis.rows _ _).mp wy).1).mp ((basis.single j' y).1.mp wy)).symm⟩
    · have off (D : M.obj) (h : M.mem D P.X) (s : ¬ IU4102.row P.O j D) :
          bit (binaryPayload D P.I P.B) n = 0 := by
        have e := (not_congr (eq D h)).mp s
        unfold bit at *
        by_cases u : M.mem n.v (binaryPayload D P.I P.B).v <;> simp [u] at e ⊢
      exact ⟨singleWord (negativeCode j'),(basis.single j' x).2.mpr ⟨hx,on⟩,fun y wy =>
        (off x hx on).trans ((fun e => off y e.1 e.2) ((basis.single j' y).2.mp wy)).symm⟩

def Secures {P : RawPlan M} (R x : M.obj) (mixed : Prop) (n w : N M) :=
  IU4102.row R w.v x ∧ ∀ y, IU4102.row R w.v y → Agree P mixed x y n

theorem secures_code (P : RawPlan M) (R x : M.obj) (mixed : Prop)
    {n w : Γ → N M} (dn : Num A n) (dw : Num A w) :
    D A (fun t => Secures (P:=P) R x mixed (n t) (w t)) := by
  apply D.and (rowCode (V.const R) dw.v (V.const x))
  apply D.all
  let y := V.last A
  exact (rowCode (V.const R) dw.up.v y).imp
    (agree_code P mixed (V.const x) y dn.up)

theorem secure_join (P : RawPlan M) {C R x : M.obj} (basis : Refined P C R) {m : Prop}
    {n u v : N M} (b : Secures (P:=P) R x m n u) (xv : IU4102.row R v.v x) :
    Secures (P:=P) R x m n (joinWord u v) :=
  ⟨(basis.join _ _ _).mpr ⟨b.1,xv⟩,fun _ e => b.2 _ ((basis.join _ _ _).mp e).1⟩

/-- There is an actual signed finite-neighborhood cell deciding any
    prescribed internal initial segment of the decoded streams. -/
theorem prefix_force (P : RawPlan M) {C R x : M.obj} (basis : Refined P C R)
    (hL : HasPaths P → Unbounded P.L) (hx : M.mem x P.X) (n : N M) :
    ∃ w : N M, Secures (P:=P) R x (HasPaths P) n w := by
  apply D.ind (r:=fun n => ∃ w : N M, Secures (P:=P) R x (HasPaths P) n w) _ _ _ n
  · apply D.exN
    exact secures_code P R x (HasPaths P) (Num.norm (V.root M)).up (Num.norm (V.last (base M)))
  · obtain ⟨w,hw,wx⟩ := basis.basic.2.1 x hx
    exact ⟨⟨w,hw⟩,wx,fun _ _ => ⟨fun _ i e => (lt0 i e).elim,fun i e => (lt0 i e).elim⟩⟩
  · rintro i ⟨w,sw⟩
    obtain ⟨v,vx,hv⟩ := force_binary P basis hx i
    let l := joinWord w v
    have sl := secure_join P basis sw vx
    have b (y : M.obj) (hy : IU4102.row R l.v y) :=
      hv y ((basis.join _ _ _).mp hy).2
    by_cases hp : HasPaths P
    · obtain ⟨j,jx,hj⟩ := force_natural P basis (hL hp) hx i
      refine ⟨joinWord l j,(basis.join _ _ _).mpr ⟨sl.1,jx⟩,fun y hy => ?_⟩
      obtain ⟨yl,yj⟩ := (basis.join _ _ _).mp hy
      exact ⟨fun hp' k hk => (ltS.mp hk).elim (fun e => e.symm ▸ hj y yj) (sl.2 _ yl |>.1 hp' k),
        fun k hk => (ltS.mp hk).elim (fun e => e.symm ▸ b y yl) (sl.2 _ yl |>.2 k)⟩
    · refine ⟨l,sl.1,fun y yl => ⟨fun e => (hp e).elim,fun k hk => ?_⟩⟩
      exact (ltS.mp hk).elim (fun e => e.symm ▸ b y yl) (sl.2 _ yl |>.2 k)



open InvariantsUniversality.Chapter6.InternalJ in
theorem fullCantor_dense (M : Model.{u}) : DenseChart (cantor M) :=
  fun w => let ⟨p,h,_⟩ := valid_dense w
    ⟨p,h,(M.power_spec _ _).mpr p.sub⟩

private theorem from_prefix (p : Real M) (n : N M) : Fits p (tab n (bit p)) := by
  intro i h
  rw [lo_tab] at h
  rw [look_tab (bitIn p) h,bit_bool]

private theorem agree_prefix {p q : Real M} {n : N M}
    (h : Fits q (tab n (bit p))) : IU4101Cantor.Agree p q n := by
  intro i hi
  have lt : i < lo (tab n (bit p)) := by rw [lo_tab]; exact hi
  exact ((from_prefix p n) i lt).trans (h i lt).symm

private def mixedCode (P : RawPlan M) (x : M.obj) :=
  pack (naturalPayload x P.I P.L) (binaryPayload x P.I P.B)

/-- Actual source chart of the pinned physical raw addressed diagram,
    with the literal signed finite-cylinder basis and unaltered source X.
    The full Cantor branch is used only if there are no limit coordinates. -/
theorem actual_raw_chart (P : RawPlan M) (hL : HasPaths P → Unbounded P.L) :
    ∃ C R G f, Refined P C R ∧ Chart P.X R G f ∧ DenseChart G := by
  obtain ⟨C,R,basis⟩ := actual_refined P
  by_cases l : HasPaths P
  · obtain ⟨G,gG,dG,eG⟩ := actual_image M
    let n := natural_payload_code (V.root M) (V.const P.I) (V.const P.L)
    let b := binary_payload_code (V.root M) (V.const P.I) (V.const P.B)
    obtain ⟨f,gf,vf⟩ := graph_exact P.X (P:=IU4102.el G) (pack_code n b).v (fun x _ =>
      (eG _).mpr (pack_valid (natural_payload_inside x P.I P.L) _))
    have back {x : M.obj} {p : Real M} (v : IU4102.val f x p.v) :
        numeral p = naturalPayload x P.I P.L ∧ tails p = binaryPayload x P.I P.B := by
      have e : p = mixedCode P x := Real.ext ((vf _ _).mp v).2
      rw [e]
      exact ⟨numeral_pack (natural_payload_inside x P.I P.L) _,tails_pack (natural_payload_inside x P.I P.L) _⟩
    refine ⟨C,R,G,f,basis,⟨gf,?_,?_,gG,?_,?_⟩,dG⟩
    · intro z hz
      let p : Real M := ⟨z,(M.power_spec _ _).mp (gG _ hz)⟩
      let x := rebuild P.a P.I P.B P.L (graphOf (numeral p)) (tails p)
      have n := rebuilt_natural (B:=P.B) (f:=graphOf (numeral p)) (tails p) P.index P.one (hL l) (fun j => (P.classes j).2)
      have b := rebuilt_binary (L:=P.L) (f:=graphOf (numeral p)) (tails p) P.index P.one P.bi (fun j => (P.classes j).1)
      refine ⟨x,(vf _ _).mpr ⟨(P.raw x).mpr (rebuilt_maps P.a P.I P.B P.L (graphOf (numeral p)) (tails p)),?_⟩⟩
      change p.v = (mixedCode P x).v
      unfold mixedCode
      rw [n,b,(numeral_inside p).graph.fun_eq,pack_unpack ((eG p).mp hz)]
    · intro x y z xz yz
      let p : Real M := ⟨z,(M.power_spec _ _).mp (gG _ (IU4103.typed gf xz).2)⟩
      have ⟨nx,bx⟩ := back (p:=p) xz
      have ⟨ny,by'⟩ := back (p:=p) yz
      exact raw_payload_injective P.H P.hw P.index P.one P.classes P.bi hL
        ((P.raw x).mp ((vf _ _).mp xz).1) ((P.raw y).mp ((vf _ _).mp yz).1)
        (nx.symm.trans ny) (bx.symm.trans by')
    · intro x p w xp pw
      have hx := ((vf _ _).mp xp).1
      obtain ⟨i,hi,h⟩ := prefix_force P basis hL hx (lo w)
      refine ⟨i,hi,fun y q yq yi => ?_⟩
      have a := h y yi
      have e := pack_agree (natural_payload_inside x P.I P.L)
        (natural_payload_inside y P.I P.L) (a.1 l) a.2
      change IU4101Cantor.Agree (mixedCode P x) (mixedCode P y) (lo w) at e
      have ep : p = mixedCode P x := Real.ext ((vf _ _).mp xp).2
      have eq : q = mixedCode P y := Real.ext ((vf _ _).mp yq).2
      rw [←ep,←eq] at e
      exact fun j hj => (e j hj).symm.trans (pw j hj)
    · intro x p i xp xi
      have v := (eG p).mp (IU4103.typed gf xp).2
      obtain ⟨n,h⟩ := finite_control P basis (HasPaths P) id hL i
      obtain ⟨m,e⟩ := unpack_agree v n
      refine ⟨tab m (bit p),from_prefix p m,fun y q yq hq => ?_⟩
      have ⟨xN,xB⟩ := back xp
      have ⟨yN,yB⟩ := back yq
      obtain ⟨a,b⟩ := e q (agree_prefix hq)
      rw [xN,yN] at a
      rw [xB,yB] at b
      exact (h x y ((vf _ _).mp xp).1 ((vf _ _).mp yq).1 ⟨fun _ => a,b⟩).mp xi
  · let G := InvariantsUniversality.Chapter6.InternalJ.cantor M
    obtain ⟨f,gf,vf,one,onto⟩ := actual_binary_payload_bijection P.H P.hw P.index P.one
      (fun n => (P.classes n).1) P.bi l P.raw
    refine ⟨C,R,G,f,basis,⟨gf,onto,one,fun _ h => h,?_,?_⟩,fullCantor_dense M⟩
    · intro x p w xp pw
      obtain ⟨i,hi,h⟩ := prefix_force P basis hL ((vf _ _).mp xp).1 (lo w)
      refine ⟨i,hi,fun y q yq yi => ?_⟩
      have e := (h y yi).2
      have ep : p = binaryPayload x P.I P.B := Real.ext ((vf _ _).mp xp).2
      have eq : q = binaryPayload y P.I P.B := Real.ext ((vf _ _).mp yq).2
      rw [←ep,←eq] at e
      exact fun j hj => (e j hj).symm.trans (pw j hj)
    · intro x p i xp xi
      obtain ⟨n,h⟩ := finite_control P basis (HasPaths P) id hL i
      refine ⟨tab n (bit p),from_prefix p n,fun y q yq hq => ?_⟩
      have e := agree_prefix hq
      have ep : p = binaryPayload x P.I P.B := Real.ext ((vf _ _).mp xp).2
      have eq : q = binaryPayload y P.I P.B := Real.ext ((vf _ _).mp yq).2
      rw [ep,eq] at e
      exact (h x y ((vf _ _).mp xp).1 ((vf _ _).mp yq).1 ⟨fun e => (l e).elim,e⟩).mp xi



/-- Actual raw product chart for any supplied same-model physical
    addressed carrier at a positive countable ordinal height. The
    ordinal injection used for payload coordinates is built from the
    countability premise and need not equal the old basis' private
    coordinate label graph. The *raw carrier* and original tests stay
    unchanged. -/
theorem chart_from_actual_basis (M : Model.{u}) (HZ : @IU4102.ZF M.obj (membership M))
    (hw : IU4102.omega M.omega) {a X O J S z u v t : M.obj}
    (oa : IU4102.ord a) (na : ¬ IU4102.void a)
    (cnt : IU4102.emb (IU4102.el a) (IU4102.el M.omega))
    (raw : ∀ D, M.mem D X ↔ RawAddressData M.omega a D)
    (old : IU4101.Basic M.omega X O)
    (places : CoordinatePlan M.omega a J S z u v t)
    (rows : ∀ j U, IU4102.val O j U ↔ M.mem j M.omega ∧
      IndexedRawCylinder X J S z u v t j U) :
    ∃ (P : RawPlan M) (C R G f : M.obj), P.a = a ∧ P.X = X ∧ P.O = O ∧
      Refined P C R ∧ Chart X R G f ∧ DenseChart G := by
  obtain ⟨I,i,one⟩ := cnt
  obtain ⟨B,L,_,_,classes⟩ := actual_coordinate_sets a I
  obtain ⟨bi,li⟩ := coordinate_classes_unbounded HZ oa na i classes
  let P : RawPlan M := ⟨a,X,I,J,S,z,u,v,t,O,B,L,HZ,hw,i,one,raw,old,places,rows,classes,bi⟩
  obtain ⟨C,R,G,f,r,h,d⟩ := actual_raw_chart P li.mpr
  exact ⟨P,C,R,G,f,rfl,rfl,rfl,r,h,d⟩

/-- Same theorem on the exact physical carrier with its bank generated
    from the existing, checked actualRawBasic producer. -/
theorem chart_of_physical_carrier (M : Model.{u}) (HZ : @IU4102.ZF M.obj (membership M))
    (hw : IU4102.omega M.omega) (ad : IU4102.AD M.omega) {a X : M.obj}
    (oa : IU4102.ord a) (na : ¬ IU4102.void a)
    (cnt : IU4102.emb (IU4102.el a) (IU4102.el M.omega))
    (raw : ∀ D, M.mem D X ↔ RawAddressData M.omega a D) :
    ∃ (P : RawPlan M) (C R G f : M.obj), P.a = a ∧ P.X = X ∧
      Refined P C R ∧ Chart X R G f ∧ DenseChart G := by
  obtain ⟨O,J,S,z,u,v,t,basis,places,rows⟩ := actualRawBasic HZ hw ad cnt raw
  obtain ⟨P,C,R,G,f,e,h,_,s,b,d⟩ := chart_from_actual_basis M HZ hw oa na cnt raw basis places rows
  exact ⟨P,C,R,G,f,e,h,s,b,d⟩


end IU4101PhysicalTopology
