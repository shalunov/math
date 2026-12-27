import Preservation16410
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Ring

/-! Definability with finitely many parameters over the public membership language.
The context is an assignment, indexed by arbitrary external test points. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X Y : Type u}
abbrev Ctx (M : ZFCModel.{u}) (X : Type u) := X → Nat → M.obj

def bindC (C : M.Ctx X) : M.Ctx (X × M.obj) := fun x => push x.2 (C x.1)
def Fits (C : M.Ctx X) (l : List M.obj) (k : M.obj → Nat) (j : Nat → Nat)
    (x : X) (v : Nat → M.obj) :=
  (∀ c, c ∈ l → v (k c) = c) ∧ (∀ i, v (j i) = C x i)

def DP (C : M.Ctx X) (P : X → Prop) : Prop :=
  ∃ l : List M.obj, ∀ (k : M.obj → Nat) (j : Nat → Nat), ∃ p : Formula,
    ∀ x v, Fits C l k j x v → (p.holds M.mem v ↔ P x)

def DF (C : M.Ctx X) (f : X → M.obj) : Prop :=
  ∃ l : List M.obj, ∀ (k : M.obj → Nat) (j : Nat → Nat) (i : Nat), ∃ p : Formula,
    ∀ x v, Fits C l k j x v → (p.holds M.mem v ↔ v i = f x)

variable {C : M.Ctx X} {P Q : X → Prop} {f g : X → M.obj}

theorem DF.var (C : M.Ctx X) (i : Nat) : DF C (fun x => C x i) :=
  ⟨[],fun _ j r => ⟨.eq r (j i),fun _ _ h => (congrArg _ (h.2 i) : _ = _).to_iff⟩⟩

theorem DF.const (C : M.Ctx X) (a : M.obj) : DF C (fun _ => a) :=
  ⟨[a],fun k _ r => ⟨.eq r (k a),fun _ _ h =>
    (congrArg _ (h.1 a (List.mem_cons_self)) : _ = _).to_iff⟩⟩

theorem DF.graph (h : DP (bindC C) (fun x => x.2 = f x.1)) : DF C f := by
  obtain ⟨l,r⟩ := h
  refine ⟨l,fun k j i => ?_⟩
  obtain ⟨p,t⟩ := r k (push i j)
  refine ⟨p,fun x v e => t (x,v i) v ⟨e.1,?_⟩⟩
  rintro (_|a)
  · rfl
  · exact e.2 a

theorem DF.here (C : M.Ctx X) : DF (bindC C) (fun x => x.2) :=
  DF.var _ 0

theorem DF.up (h : DF C f) : DF (bindC C) (fun x => f x.1) := by
  obtain ⟨l,r⟩ := h
  refine ⟨l,fun k j i => ?_⟩
  obtain ⟨p,t⟩ := r k (fun n => j (n+1)) i
  exact ⟨p,fun x v e => t x.1 v ⟨e.1,fun n => e.2 (n+1)⟩⟩

theorem DP.imp (a : DP C P) (b : DP C Q) : DP C (fun x => P x → Q x) := by
  obtain ⟨l,h⟩ := a
  obtain ⟨m,r⟩ := b
  refine ⟨l++m,fun k j => ?_⟩
  obtain ⟨p,t⟩ := h k j
  obtain ⟨q,u⟩ := r k j
  exact ⟨.imp p q,fun x v e => imp_congr
    (t x v ⟨fun c g => e.1 c (List.mem_append_left _ g),e.2⟩)
    (u x v ⟨fun c g => e.1 c (List.mem_append_right _ g),e.2⟩)⟩

theorem DP.neg (a : DP C P) : DP C (fun x => ¬P x) :=
  a.imp (Q := fun _ => False) ⟨[],fun _ _ => ⟨.bot,fun _ _ _ => Iff.rfl⟩⟩

theorem DP.congr (a : DP C P) (h : ∀ x, P x ↔ Q x) : DP C Q := by
  obtain ⟨l,r⟩ := a
  refine ⟨l,fun k j => ?_⟩
  obtain ⟨p,t⟩ := r k j
  exact ⟨p,fun x v e => (t x v e).trans (h x)⟩

theorem DP.both (a : DP C P) (b : DP C Q) : DP C (fun x => P x ∧ Q x) :=
  (a.imp b.neg).neg.congr fun _ =>
    ⟨fun h => ⟨Classical.byContradiction (fun n => h fun p _ => n p),
     Classical.byContradiction (fun n => h fun _ => n)⟩,fun h n => n h.1 h.2⟩

theorem DP.either (a : DP C P) (b : DP C Q) : DP C (fun x => P x ∨ Q x) :=
  (a.neg.imp b).congr fun x => ⟨fun h => (Classical.em (P x)).elim Or.inl
    (fun n => .inr (h n)), fun h n => h.elim (fun p => (n p).elim) id⟩

theorem DP.iff (a : DP C P) (b : DP C Q) : DP C (fun x => P x ↔ Q x) :=
  ((a.imp b).both (b.imp a)).congr fun _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem DP.every {R : X → M.obj → Prop}
    (h : DP (bindC C) (fun x => R x.1 x.2)) : DP C (fun x => ∀ y, R x y) := by
  obtain ⟨l,r⟩ := h
  refine ⟨l,fun k j => ?_⟩
  obtain ⟨p,t⟩ := r (fun a => k a+1) (push 0 (fun i => j i+1))
  refine ⟨.all p,fun x v e => forall_congr' fun y =>
    t (x,y) (push y v) ⟨fun a m => e.1 a m,?_⟩⟩
  rintro (_|i)
  · rfl
  · exact e.2 i

theorem DP.some {R : X → M.obj → Prop}
    (h : DP (bindC C) (fun x => R x.1 x.2)) : DP C (fun x => ∃ y, R x y) :=
  (DP.every (R := fun x y => ¬R x y) h.neg).neg.congr fun _ =>
    ⟨fun n => Classical.byContradiction fun no => n fun y h => no ⟨y,h⟩,
      fun ⟨y,h⟩ n => n y h⟩

theorem DF.test (h : DF C f) : DP (bindC C) (fun x => x.2 = f x.1) := by
  obtain ⟨l,r⟩ := h.up
  refine ⟨l,fun k j => ?_⟩
  obtain ⟨p,t⟩ := r k j (j 0)
  refine ⟨p,fun x v e => (t x v e).trans ?_⟩
  exact (congrArg (fun b => b = f x.1) (e.2 0)).to_iff

theorem DF.use {R : X → M.obj → Prop} (h : DF C f)
    (q : DP (bindC C) (fun x => R x.1 x.2)) : DP C (fun x => R x (f x)) :=
  (DP.some (R := fun x y => y = f x ∧ R x y) (h.test.both q)).congr fun _ =>
    ⟨fun ⟨_,e,p⟩ => e ▸ p,fun p => ⟨_,rfl,p⟩⟩

theorem DP.eq (a : DF C f) (b : DF C g) : DP C (fun x => f x = g x) :=
  a.use (R := fun x y => y = g x) b.test

theorem DP.mem (a : DF C f) (b : DF C g) : DP C (fun x => M.mem (f x) (g x)) := by
  apply a.use (R := fun x y => M.mem y (g x))
  apply b.up.use (R := fun x z => M.mem x.2 z)
  exact ⟨[],fun _ j => ⟨.mem (j 1) (j 0),fun x v h =>
    iff_of_eq (congrArg₂ M.mem (h.2 1) (h.2 0))⟩⟩

macro "base16410" : tactic => `(tactic|
  repeat first | apply DP.mem | apply DP.eq | apply DP.both | apply DP.either
               | apply DP.iff | apply DP.neg | apply DP.imp | apply DP.some | apply DP.every
               | apply DF.here | apply DF.const | apply DF.up)

theorem DF.pair (a : DF C f) (b : DF C g) :
    DF C (fun x => M.pair (f x) (g x)) := by
  apply DF.graph
  have h : DP (bindC C) (fun x => ∀ z, M.mem z x.2 ↔ z = f x.1 ∨ z = g x.1) :=
    DP.every ((DP.mem (DF.here _) (DF.here _).up).iff
      ((DP.eq (DF.here _) a.up.up).either (DP.eq (DF.here _) b.up.up)))
  apply h.congr
  exact fun x => ⟨fun u => M.laws.ext _ _ fun z => (u z).trans (M.laws.pair_spec _ _ _).symm,
    fun e z => e.symm ▸ M.laws.pair_spec _ _ z⟩

theorem DF.ordered (a : DF C f) (b : DF C g) :
    DF C (fun x => M.ordered (f x) (g x)) := (a.pair a).pair (a.pair b)

theorem DP.atPair (a : DF C f) (b : DF C g) {w : X → M.obj} (d : DF C w) :
    DP C (fun x => M.atPair (f x) (g x) (w x)) := DP.mem (b.ordered d) a

end IU16410.ZFCModel
