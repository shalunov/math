import Mathlib.ModelTheory.Definability

/-!
The semantics for §8.2.2 uses one arbitrary first-order membership structure.
There is no assumption that its natural numbers are externally well-founded.
-/
namespace IU822Internal
universe u

abbrev L : FirstOrder.Language.{0,0} :=
  ⟨fun _ => Empty, fun n => PLift (n = 2)⟩

variable {M : Type u} [L.Structure M]

def mem (x y : M) : Prop :=
  @FirstOrder.Language.Structure.RelMap L M _ 2 ⟨rfl⟩
    (fun i => if i = 0 then x else y)

def pairSet (p x y : M) : Prop := ∀ z, mem z p ↔ z = x ∨ z = y

def orderedPair (p x y : M) : Prop :=
  ∃ s t, pairSet s x x ∧ pairSet t x y ∧ pairSet p s t

def sub (x y : M) : Prop := ∀ z, mem z x → mem z y

def zero (x : M) : Prop := ∀ y, ¬ mem y x

def succ (x y : M) : Prop := ∀ z, mem z y ↔ mem z x ∨ z = x

def inductiveSet (a : M) : Prop :=
  (∃ e, zero e ∧ mem e a) ∧ ∀ x, mem x a → ∃ y, succ x y ∧ mem y a

def omega (w : M) : Prop := inductiveSet w ∧ ∀ a, inductiveSet a → sub w a

def nat (x : M) : Prop := ∃ w, omega w ∧ mem x w

def bit (x : M) : Prop := zero x ∨ ∃ e, zero e ∧ succ e x

def app (f x y : M) : Prop := ∃ p, orderedPair p x y ∧ mem p f

def graph (f a b : M) : Prop :=
  (∀ p, mem p f → ∃ x y, mem x a ∧ mem y b ∧ orderedPair p x y) ∧
  ∀ x, mem x a → ∃! y, app f x y

def isTwo (t : M) : Prop := ∀ x, mem x t ↔ bit x

def binary (r : M) : Prop := ∃ w t, omega w ∧ isTwo t ∧ graph r w t

def baire (z : M) : Prop := ∃ w, omega w ∧ graph z w w

/-- An internal graph of the successive values x, x+1, ..., x+y. -/
def add (x y z : M) : Prop :=
  ∃ w n e f, omega w ∧ mem x w ∧ mem y w ∧ mem z w ∧
    succ y n ∧ zero e ∧ graph f n w ∧ app f e x ∧ app f y z ∧
    ∀ i, mem i y → ∃ j a b, succ i j ∧ app f i a ∧ app f j b ∧ succ a b

/-- Internal iteration of addition on the ordinal y+1. -/
def mul (x y z : M) : Prop :=
  ∃ w n e f, omega w ∧ mem x w ∧ mem y w ∧ mem z w ∧
    succ y n ∧ zero e ∧ graph f n w ∧ app f e e ∧ app f y z ∧
    ∀ i, mem i y → ∃ j a b, succ i j ∧ app f i a ∧ app f j b ∧ add a x b

end IU822Internal
