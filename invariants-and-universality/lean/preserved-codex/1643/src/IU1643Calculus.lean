import Mathlib.SetTheory.ZFC.Ordinal

/-! A classical Hilbert calculus with de Bruijn variables. No semantic side condition
is used in the derivation rules. Set operations are symbols of a definitional
expansion. An application reads the unique value in a Kuratowski graph and
defaults to the empty set when no unique value exists. -/

namespace InvariantsUniversality.FixedMoving.FOL
universe u
noncomputable section

inductive T where
  | v : ℕ → T
  | nil : T
  | ins : T → T → T
  | union : T → T
  | pow : T → T
  | app : T → T → T

inductive F where
  | bot : F
  | mem : T → T → F
  | eq : T → T → F
  | imp : F → F → F
  | all : F → F

open T F
def neg (p : F) := imp p bot
def both (p q : F) := neg (imp p (neg q))
def either (p q : F) := imp (neg p) q
def iffF (p q : F) := both (imp p q) (imp q p)
def ex (p : F) := neg (all (neg p))
def opair (x y : T) := ins (ins x nil) (ins (ins x (ins y nil)) nil)

def push {α : Type*} (x : α) (e : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => e i

def T.sub (s : ℕ → T) : T → T
  | v i => s i
  | nil => nil
  | ins a b => ins (a.sub s) (b.sub s)
  | union a => union (a.sub s)
  | pow a => pow (a.sub s)
  | app a b => app (a.sub s) (b.sub s)

def skip : ℕ → T := fun n => v (n+1)
def under (s : ℕ → T) := push (v 0) (fun n => (s n).sub skip)

def F.sub (s : ℕ → T) : F → F
  | bot => bot
  | mem a b => mem (a.sub s) (b.sub s)
  | eq a b => eq (a.sub s) (b.sub s)
  | imp p q => imp (p.sub s) (q.sub s)
  | all p => all (p.sub (under s))

def inst (p : F) (t : T) := p.sub (push t v)

def graphAt (f x y : ZFSet.{u}) : Prop := ∀ z, ZFSet.pair x z ∈ f ↔ z = y

def valAt (f x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ y, graphAt f x y then h.choose else ∅

theorem valAt_eq {f x y : ZFSet.{u}} (h : graphAt f x y) : valAt f x = y := by
  have h' : ∃ z, graphAt f x z := ⟨y,h⟩
  unfold valAt
  rw [dite_eq_left h']
  exact (h _).mp ((h'.choose_spec _).mpr rfl)

abbrev Env := ℕ → ZFSet.{u}

def ev (e : Env.{u}) : T → ZFSet.{u}
  | v i => e i
  | nil => ∅
  | ins a b => insert (ev e a) (ev e b)
  | union a => ZFSet.sUnion (ev e a)
  | pow a => ZFSet.powerset (ev e a)
  | app a b => valAt (ev e a) (ev e b)

def sat (e : Env.{u}) : F → Prop
  | bot => False
  | mem a b => ev e a ∈ ev e b
  | eq a b => ev e a = ev e b
  | imp p q => sat e p → sat e q
  | all p => ∀ x, sat (push x e) p

theorem ev_sub (e : Env.{u}) (s : ℕ → T) (t : T) :
    ev e (t.sub s) = ev (fun n => ev e (s n)) t := by
  induction t <;> simp only [ev,T.sub, *]

theorem env_under (e : Env.{u}) (s : ℕ → T) (x : ZFSet.{u}) :
    (fun n => ev (push x e) (under s n)) = push x (fun n => ev e (s n)) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact ev_sub (push x e) skip (s n)

theorem sat_sub (e : Env.{u}) (s : ℕ → T) (p : F) :
    sat e (p.sub s) ↔ sat (fun n => ev e (s n)) p := by
  induction p generalizing s e <;> simp only [F.sub,sat,ev_sub, *,env_under]

theorem sat_inst (e : Env.{u}) (p : F) (t : T) :
    sat e (inst p t) ↔ sat (push (ev e t) e) p := by
  have E : (fun n => ev e (push t v n)) = push (ev e t) e := by
    funext n
    cases n <;> rfl
  rw [inst,sat_sub,E]

theorem sat_neg (e : Env.{u}) (p : F) : sat e (neg p) ↔ ¬sat e p := Iff.rfl
theorem sat_both (e : Env.{u}) (p q : F) : sat e (both p q) ↔ sat e p ∧ sat e q := by
  simp [both,sat_neg,sat]
theorem sat_either (e : Env.{u}) (p q : F) : sat e (either p q) ↔ sat e p ∨ sat e q := by
  simp [either,sat,sat_neg,imp_iff_or_not,or_comm]
theorem sat_iff (e : Env.{u}) (p q : F) : sat e (iffF p q) ↔ (sat e p ↔ sat e q) := by
  simp only [iffF,sat_both,sat,iff_iff_implies_and_implies]
theorem sat_ex (e : Env.{u}) (p : F) : sat e (ex p) ↔ ∃ x, sat (push x e) p := by
  simp [ex,sat_neg,sat]

/-- Theorems have no undischarged assumptions. Arbitrary parameters may
be generalized. The theory is specified by a predicate on formulas. -/
inductive Proof (A : F → Prop) : F → Prop where
  | ax {p} : A p → Proof A p
  | k (p q) : Proof A (imp p (imp q p))
  | s (p q r) : Proof A (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | classical (p q) : Proof A (imp (imp (neg p) (neg q)) (imp q p))
  | forallImp (p q) : Proof A (imp (all (imp p q)) (imp (all p) (all q)))
  | vac (p) : Proof A (imp p (all (p.sub skip)))
  | spec (p t) : Proof A (imp (all p) (inst p t))
  | refl (t) : Proof A (eq t t)
  | leibniz (p a b) : Proof A (imp (eq a b) (imp (inst p a) (inst p b)))
  | mp {p q} : Proof A (imp p q) → Proof A p → Proof A q
  | gen {p} : Proof A p → Proof A (all p)

theorem sound {A : F → Prop} (hA : ∀ p, A p → ∀ e : Env.{u}, sat e p)
    {p : F} (h : Proof A p) : ∀ e : Env.{u}, sat e p := by
  induction h with
  | ax ha => exact hA _ ha
  | k => exact fun _ hp _ => hp
  | s => exact fun _ h g hp => h hp (g hp)
  | classical => exact fun _ h hq => Classical.byContradiction fun h' => h h' hq
  | forallImp => exact fun _ h g x => h x (g x)
  | vac p =>
    intro e hp x
    exact (sat_sub (push x e) skip p).mpr hp
  | spec p t => exact fun e h => (sat_inst e p t).mpr (h (ev e t))
  | refl => exact fun _ => rfl
  | leibniz p a b =>
    intro e hab ha
    change ev e a = ev e b at hab
    rw [sat_inst, ← hab]
    exact (sat_inst e p a).mp ha
  | mp _ _ ih1 ih2 => exact fun e => ih1 e (ih2 e)
  | gen _ ih => exact fun e x => ih (push x e)

end
end InvariantsUniversality.FixedMoving.FOL
