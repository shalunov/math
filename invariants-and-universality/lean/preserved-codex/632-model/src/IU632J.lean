import Mathlib.Basic.ExistsUnique
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {V : Type u} (e : V → V → Prop)

def sub (x y : V) := ∀ a, e a x → e a y
def inductiveSet (x : V) :=
  (∃ z, e z x ∧ ∀ a, ¬ e a z) ∧
  ∀ a, e a x → ∃ b, e b x ∧ ∀ t, e t b ↔ e t a ∨ t = a
def data (w C Q : V) :=
  (inductiveSet e w ∧ ∀ x, inductiveSet e x → sub e w x) ∧
  (∀ x, e x C ↔ sub e x w) ∧
  ∀ a, e a Q ↔ ∃ x, e x C ∧ ∀ y, e y a ↔ e y C ∧
    ∃ n, e n w ∧ ∀ i, e i w → ¬ e i n → (e i x ↔ e i y)
def op (a b p : V) := ∀ t, e t p ↔
  (∀ z, e z t ↔ z = a) ∨ (∀ z, e z t ↔ z = a ∨ z = b)
def app (f a b : V) := ∃ p, e p f ∧ op e a b p
def graph (f : V) (A B : V → Prop) :=
  (∀ p, e p f → ∃ a b, A a ∧ B b ∧ op e a b p) ∧
  ∀ a, A a → ∃! b, B b ∧ app e f a b
def full (s Q : V) := sub e s Q ∧ ∃ f,
  graph e f (fun x => e x Q) (fun y => e y s) ∧
  ∀ y, e y s → ∃! x, e x Q ∧ app e f x y
def triple (s t : V) := sub e t s ∧ ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
  ∀ a, e a t ↔ a = x ∨ a = y ∨ a = z
def product (Q C p : V) := ∃ a b, e a Q ∧ e b C ∧ op e a b p
def hits (Q : V) (B : V → Prop) := ∃ j, graph e j (triple e Q) B ∧
  ∀ s, full e s Q → ∀ b, B b → ∃ t, triple e s t ∧ app e j t b
def FixedJ (w C Q : V) := data e w C Q ∧ hits e Q (product e Q C)

end InvariantsUniversality.Chapter6.InternalJ
