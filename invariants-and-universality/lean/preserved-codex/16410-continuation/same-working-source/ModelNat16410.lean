import InternalSeparation16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.ZFCModel
universe u
structure N (M : ZFCModel.{u}) where
  val : M.obj
  nat : M.mem val M.omega

variable {M : ZFCModel.{u}} {X : Type u} {C : M.Ctx X}

namespace N
theorem ext {x y : N M} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg₂' h
  where
    congrArg₂' {a b : M.obj} {u : M.mem a M.omega} {v : M.mem b M.omega}
        (e : a = b) : N.mk a u = N.mk b v := by subst b; rfl

instance : Zero (N M) := ⟨⟨M.empty,M.laws.infinity.1.1⟩⟩
def next (a : N M) : N M := ⟨M.succ a.val,M.laws.infinity.1.2 _ a.nat⟩
instance : One (N M) := ⟨(0 : N M).next⟩

def read (M : ZFCModel.{u}) (x : M.obj) : N M := by
  classical
  exact if h : M.mem x M.omega then ⟨x,h⟩ else 0

theorem val_read (x : M.obj) (h : M.mem x M.omega) : (read M x).val = x := by
  unfold read; rw [dite_eq_left h]

@[simp] theorem read_val (a : N M) : read M a.val = a := ext (val_read _ a.nat)

theorem next_ne (x : N M) : x.next ≠ 0 := fun h => M.succ_ne _ (congrArg val h)
theorem card (x : N M) : M.Card x.val := M.finite_card x.nat

instance : LE (N M) := ⟨fun x y => M.AtMost x.val y.val⟩
instance : LT (N M) := ⟨fun x y => M.mem x.val y.val⟩

theorem below {x y : N M} (h : x < y) : x ≤ y :=
  sub_bound (M.omega_ord.2.1 _ y.nat _ h)

theorem irr {x y : N M} (h : x < y) (e : y ≤ x) : False := smaller y.card h e

instance : LinearOrder (N M) where
  le_refl a := M.refl_bound a.val
  le_trans _ _ _ := ZFCModel.trans
  le_antisymm x y p q := by
    rcases M.omega_ord.2.2 _ _ x.nat y.nat with e|e|e
    · exact ext e
    · exact (irr (x := x) (y := y) e q).elim
    · exact (irr (x := y) (y := x) e p).elim
  lt_iff_le_not_ge x y := by
    refine ⟨fun e => ⟨below e,irr e⟩,fun ⟨p,q⟩ => ?_⟩
    rcases M.omega_ord.2.2 _ _ x.nat y.nat with e|e|e
    · exact (q ((ext e) ▸ p)).elim
    · exact e
    · exact (q (below (x := y) (y := x) e)).elim
  le_total x y := by
    rcases M.omega_ord.2.2 _ _ x.nat y.nat with e|e|e
    · exact .inl (show M.AtMost x.val y.val from e ▸ M.refl_bound x.val)
    · exact .inl (below e)
    · exact .inr (below e)
  toDecidableLE := Classical.decRel _

theorem nonneg (a : N M) : 0 ≤ a := le_of_not_gt (M.laws.empty_spec _)
theorem lt_next (a : N M) : a < a.next := (M.mem_succ _ _).mpr (.inr rfl)
theorem lt_next_iff {a b : N M} : a < b.next ↔ a ≤ b := by
  refine ⟨fun h => ?_,fun h => lt_of_le_of_lt h b.lt_next⟩
  rcases (M.mem_succ _ _).mp h with e|e
  · exact below e
  · exact le_of_eq (ext e)
theorem next_le_iff {a b : N M} : a.next ≤ b ↔ a < b :=
  not_lt.symm.trans (not_congr lt_next_iff |>.trans not_le)
theorem next_lt {a b : N M} : a.next < b.next ↔ a < b := lt_next_iff.trans next_le_iff
theorem pos {x : N M} (h : x ≠ 0) : 0 < x := lt_of_le_of_ne x.nonneg h.symm
theorem pred (x : N M) : x = 0 ∨ ∃ y, x = next y := by
  rcases M.pred _ x.nat with e|⟨y,m,e⟩
  · exact .inl (ext e)
  · exact .inr ⟨⟨y,m⟩,ext e⟩

end N

def DN (C : M.Ctx X) (f : X → N M) := DF C (fun x => (f x).val)

variable {f g : X → N M}

theorem DN.const (C : M.Ctx X) (a : N M) : DN C (fun _ => a) := DF.const _ _
theorem DN.up (a : DN C f) : DN (bindC C) (fun x => f x.1) := DF.up a
theorem DN.next (a : DN C f) : DN C (fun x => (f x).next) := DF.succ a
theorem DF.valN (a : DN C f) : DF C (fun x => (f x).val) := a

theorem DN.read {t : X → M.obj} (a : DF C t) :
    DN C (fun x => N.read M (t x)) := by
  apply DF.graph
  have h : DP (bindC C) (fun x => (M.mem (t x.1) M.omega ∧ x.2 = t x.1) ∨
      (¬M.mem (t x.1) M.omega ∧ x.2 = M.empty)) := by df16410
  apply h.congr
  intro x
  unfold N.read
  dsimp only
  split
  · rename_i h; simp only [h, true_and,not_true_eq_false,false_and,or_false]
  · rename_i h; simp only [h,false_and,not_false_eq_true,true_and,false_or]; rfl

theorem DP.eqN (a : DN C f) (b : DN C g) : DP C (fun x => f x = g x) :=
  (DP.eq (DF.valN a) (DF.valN b)).congr fun _ => ⟨N.ext,congrArg N.val⟩
theorem DP.ltN (a : DN C f) (b : DN C g) : DP C (fun x => f x < g x) :=
  DP.mem (DF.valN a) (DF.valN b)
theorem DP.leN (a : DN C f) (b : DN C g) : DP C (fun x => f x ≤ g x) :=
  (DP.ltN b a).neg.congr fun _ => not_lt

theorem DP.allN {R : X → N M → Prop}
    (h : DP (bindC C) (fun x => R x.1 (N.read M x.2))) : DP C (fun x => ∀ n, R x n) :=
  (DP.every (R := fun x y => R x (N.read M y)) h).congr fun _ =>
    ⟨fun g n => N.read_val n ▸ g n.val,fun g _ => g _⟩

theorem DP.exN {R : X → N M → Prop}
    (h : DP (bindC C) (fun x => R x.1 (N.read M x.2))) : DP C (fun x => ∃ n, R x n) :=
  (DP.some (R := fun x y => R x (N.read M y)) h).congr fun _ =>
    ⟨fun ⟨_,e⟩ => ⟨_,e⟩,fun ⟨n,e⟩ => ⟨n.val,(N.read_val n).symm ▸ e⟩⟩

macro "dn16410" : tactic => `(tactic|
  repeat first | assumption | apply DP.eqN | apply DP.ltN | apply DP.leN
               | apply DP.allN | apply DP.exN | apply DN.const | apply DN.read
               | apply DN.next | apply DN.up | apply DF.valN
               | apply DP.mem | apply DP.eq | apply DP.atPair
               | apply DP.equi | apply DP.graph | apply DP.product
               | apply DP.both | apply DP.either | apply DP.iff | apply DP.neg
               | apply DP.imp | apply DP.some | apply DP.every
               | apply DF.here | apply DF.input | apply DF.const | apply DF.up
               | apply DF.ordered | apply DF.pair | apply DF.succ)

theorem N.ind {P : N M → Prop} (h : DP (singleC M) (fun x => P (N.read M x)))
    (z : P 0) (s : ∀ n, P n → P n.next) (n : N M) : P n := by
  obtain ⟨A,e⟩ := M.defineSet M.omega _ h
  have spec (k : N M) : M.mem k.val A ↔ P k := by
    have t : M.mem k.val A ↔ M.mem k.val M.omega ∧ P (N.read M k.val) := e _
    rw [N.read_val,and_iff_right k.nat] at t
    exact t
  have closed : M.inductiveSet A :=
    ⟨(spec 0).mpr z,fun x u => (spec (N.mk x ((e _).mp u).1).next).mpr
      (s _ ((spec ⟨x,((e _).mp u).1⟩).mp u))⟩
  exact (spec n).mp (M.laws.infinity.2 _ closed _ n.nat)

theorem N.strong {P : N M → Prop} (h : DP (singleC M) (fun x => P (N.read M x)))
    (s : ∀ n, (∀ i, i < n → P i) → P n) (n : N M) : P n := by
  obtain ⟨A,e⟩ := M.defineSet M.omega _ h.neg
  apply Classical.byContradiction
  intro bad
  have spec (k : N M) : M.mem k.val A ↔ ¬P k := by
    have t : M.mem k.val A ↔ M.mem k.val M.omega ∧ ¬P (N.read M k.val) := e _
    rw [N.read_val,and_iff_right k.nat] at t
    exact t
  obtain ⟨a,ha,m⟩ := M.laws.foundation A (nonempty_set ((spec n).mpr bad))
  exact (spec ⟨a,((e _).mp ha).1⟩).mp ha (s _ (fun i hi =>
    Classical.byContradiction fun u => m _ hi ((spec i).mpr u)))

end IU16410.ZFCModel
