import IU321Base

/-! Literal ordinal-copy input and mixed-equality output. -/

open Set Function InvariantsUniversality.RowPermutation

namespace IU321

universe u v w

/-- The column of an actual point of Cantor space. -/
def column {α : Type*} (s : α → Xh) (r : C) : Set α := {a | r ∈ (s a).1}

/-- Finite intersections include the full column when D is empty. -/
def block {α : Type*} (s : α → Xh) (D : Finset C) : Set α :=
  {a | ∀ r ∈ D, a ∈ column s r}

def shape {α : Type*} (s : α → Xh) : Set (Set α) :=
  insert ∅ (range (block s))

def forgetX (x : X) : Xh := ⟨x.1, x.2.1⟩

def PreservesShapes (e : Xh ↪ X) : Prop :=
  ∀ (m : ℕ) (s : Fin m → Xh), shape (forgetX ∘ e ∘ s) = shape s

def OrdinalBorel {m : ℕ} (g : (Fin m ↪ X) → Ordinal.{w}) : Prop :=
  (range g).Countable ∧ ∀ o, MeasurableSet {a : Fin m → ENum | ∃ x, Presents a x ∧ g x = o}

/-- Independent §3.1.1 ordinal clause. -/
def OrdinalCopy : Prop :=
  ∀ {J : Type u} [Countable J] (k : J → ℕ)
    (g : ∀ j, (Fin (k j) ↪ X) → Ordinal.{w}), (∀ j, OrdinalBorel (g j)) →
    ∃ e : Xh ↪ X, BorelLift e ∧ PreservesShapes e ∧
      ∀ (j : J) (x y : Fin (k j) ↪ Xh), shape x = shape y →
        g j (x.trans e) = g j (y.trans e)

/-- No injectivity requirement between the sides of a joint tuple. -/
def joint {m l : ℕ} (s : Fin m ↪ Xh) (t : Fin l ↪ Xh) : Fin m ⊕ Fin l → Xh :=
  Sum.elim s t

variable {I : Type u} {Y : Type v} (n : I → ℕ) (f : ∀ i, (Fin (n i) ↪ X) → Y)

/-- True precisely on padded presentations of valid original arrays
giving equal answers. Each side is individually injective. -/
def equalArrays (i j : I) : Set ((Fin (n i) → ENum) × (Fin (n j) → ENum)) :=
  {z | ∃ s t, Presents z.1 s ∧ Presents z.2 t ∧ f i s = f j t}

def MixedBorel : Prop := ∀ i j, MeasurableSet (equalArrays n f i j)

def MixedOn (e : Xh ↪ X) : Prop :=
  ∀ (i j : I) (s s' : Fin (n i) ↪ Xh) (t t' : Fin (n j) ↪ Xh),
    shape (joint s t) = shape (joint s' t') →
    (f i (s.trans e) = f j (t.trans e) ↔ f i (s'.trans e) = f j (t'.trans e))

end IU321
