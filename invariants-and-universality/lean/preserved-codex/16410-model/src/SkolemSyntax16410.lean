import FixedCardinalConsistency
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.DeriveCountable

/-! A countable language with the operations of the public Sets type.
This language is used only for external elementary submodels. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.Hull

inductive Term where
  | var (i : Nat)
  | empty | omega | omegaOne | omegaTwo | K
  | pair (a b : Term) | app (a b : Term)
  | union (a : Term) | power (a : Term)
  deriving Countable

inductive Test where
  | eq (a b : Term) | mem (a b : Term)
  | bot | imp (a b : Test) | all (p : Test)
  deriving Countable

abbrev Asn (N : Sets.{0}) := Nat → N.obj

def Term.val (N : Sets.{0}) (s : Asn N) : Term → N.obj
  | .var i => s i
  | .empty => N.empty
  | .omega => N.omega
  | .omegaOne => N.omegaOne
  | .omegaTwo => N.omegaTwo
  | .K => N.K
  | .pair a b => N.pair (a.val N s) (b.val N s)
  | .app a b => N.app (a.val N s) (b.val N s)
  | .union a => N.sUnion (a.val N s)
  | .power a => N.power (a.val N s)

def Test.eval (N : Sets.{0}) (s : Asn N) : Test → Prop
  | .eq a b => a.val N s = b.val N s
  | .mem a b => N.mem (a.val N s) (b.val N s)
  | .bot => False
  | .imp a b => a.eval N s → b.eval N s
  | .all p => ∀ x, p.eval N (push x s)

def Term.bound : Term → Nat
  | .var i => i+1
  | .empty | .omega | .omegaOne | .omegaTwo | .K => 0
  | .pair a b | .app a b => max a.bound b.bound
  | .union a | .power a => a.bound

def Test.bound : Test → Nat
  | .eq a b | .mem a b => max a.bound b.bound
  | .bot => 0
  | .imp a b => max a.bound b.bound
  | .all p => p.bound

theorem Term.agree {N : Sets.{0}} {s t : Asn N} (a : Term)
    (h : ∀ i, i < a.bound → s i = t i) : a.val N s = a.val N t := by
  induction a with
  | var i => exact h i (Nat.lt_succ_self _)
  | pair a b ha hb | app a b ha hb =>
    simp only [Term.val,ha (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      hb (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]
  | union a ha | power a ha => simp only [Term.val,ha h]
  | _ => rfl

theorem Test.agree {N : Sets.{0}} {s t : Asn N} (p : Test)
    (h : ∀ i, i < p.bound → s i = t i) : p.eval N s ↔ p.eval N t := by
  induction p generalizing s t with
  | eq a b | mem a b =>
    rw [Test.eval, Test.eval,
      a.agree (s := s) (t := t) (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))),
      b.agree (s := s) (t := t) (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))]
  | bot => exact Iff.rfl
  | imp a b ha hb =>
    exact imp_congr (ha (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))))
      (hb (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))))
  | all p ih =>
    apply forall_congr'
    intro x
    apply ih
    rintro (_|i) hi
    · rfl
    · exact h i (Nat.lt_trans (Nat.lt_succ_self _) hi)

abbrev Expr := ∀ N : Sets.{0}, Asn N → N.obj
abbrev Pred := ∀ N : Sets.{0}, Asn N → Prop
def T (x : Expr) := ∃ a : Term, ∀ N s, a.val N s = x N s
def U (P : Pred) := ∃ p : Test, ∀ N s, p.eval N s ↔ P N s

namespace T
variable {x y : Expr}
theorem var (i) : T (fun _ s => s i) := ⟨.var i,fun _ _ => rfl⟩
theorem empty : T (fun N _ => N.empty) := ⟨.empty,fun _ _ => rfl⟩
theorem omega : T (fun N _ => N.omega) := ⟨.omega,fun _ _ => rfl⟩
theorem omegaOne : T (fun N _ => N.omegaOne) := ⟨.omegaOne,fun _ _ => rfl⟩
theorem omegaTwo : T (fun N _ => N.omegaTwo) := ⟨.omegaTwo,fun _ _ => rfl⟩
theorem K : T (fun N _ => N.K) := ⟨.K,fun _ _ => rfl⟩
theorem pair (a : T x) (b : T y) : T (fun N s => N.pair (x N s) (y N s)) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨.pair p q,fun N s => by rw [Term.val,h,k]⟩
theorem app (a : T x) (b : T y) : T (fun N s => N.app (x N s) (y N s)) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨.app p q,fun N s => by rw [Term.val,h,k]⟩
theorem union (a : T x) : T (fun N s => N.sUnion (x N s)) := by
  obtain ⟨p,h⟩ := a
  exact ⟨.union p,fun N s => by rw [Term.val,h]⟩
theorem power (a : T x) : T (fun N s => N.power (x N s)) := by
  obtain ⟨p,h⟩ := a
  exact ⟨.power p,fun N s => by rw [Term.val,h]⟩
end T

namespace U
variable {x y : Expr} {P Q : Pred}
theorem mem (a : T x) (b : T y) : U (fun N s => N.mem (x N s) (y N s)) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨.mem p q,fun N s => by rw [Test.eval,h,k]⟩
theorem eq (a : T x) (b : T y) : U (fun N s => x N s = y N s) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨.eq p q,fun N s => by rw [Test.eval,h,k]⟩
theorem imp (a : U P) (b : U Q) : U (fun N s => P N s → Q N s) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨.imp p q,fun N s => imp_congr (h N s) (k N s)⟩
theorem neg (a : U P) : U (fun N s => ¬P N s) :=
  a.imp (Q := fun _ _ => False) ⟨.bot,fun _ _ => Iff.rfl⟩
theorem congr (a : U P) (he : ∀ N s, P N s ↔ Q N s) : U Q := by
  obtain ⟨p,h⟩ := a
  exact ⟨p,fun N s => (h N s).trans (he N s)⟩
theorem both (a : U P) (b : U Q) : U (fun N s => P N s ∧ Q N s) := by
  apply (a.imp b.neg).neg.congr
  intro N s
  exact ⟨fun h => ⟨Classical.byContradiction (fun n => h fun p _ => n p),
    Classical.byContradiction (fun n => h fun _ => n)⟩, fun h k => k h.1 h.2⟩
theorem either (a : U P) (b : U Q) : U (fun N s => P N s ∨ Q N s) :=
  (a.neg.imp b).congr fun N s => ⟨fun h =>
    (Classical.em (P N s)).elim Or.inl (fun n => .inr (h n)),
    fun h n => h.elim (fun p => (n p).elim) id⟩
theorem iff (a : U P) (b : U Q) : U (fun N s => P N s ↔ Q N s) :=
  ((a.imp b).both (b.imp a)).congr fun _ _ => ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩
theorem every {R : ∀ N : Sets.{0}, Asn N → N.obj → Prop}
    (h : U (fun N s => R N (fun i => s (i+1)) (s 0))) : U (fun N s => ∀ x, R N s x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.all p,fun N s => forall_congr' fun x => hp N (push x s)⟩
theorem some {R : ∀ N : Sets.{0}, Asn N → N.obj → Prop}
    (h : U (fun N s => R N (fun i => s (i+1)) (s 0))) : U (fun N s => ∃ x, R N s x) :=
  (every (R := fun N s x => ¬R N s x) h.neg).neg.congr fun _ _ =>
    ⟨fun n => Classical.byContradiction fun no => n fun x hx => no ⟨x,hx⟩,
      fun ⟨x,hx⟩ n => n x hx⟩

end U
end IU16410.Hull
