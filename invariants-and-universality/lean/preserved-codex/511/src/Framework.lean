import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Set.Countable

/-! A complete theory presented by all parameter-free definable sets of a
monster model. These include formulas looking outside a class. No marked
imaginary type is required to be isolated. -/

namespace IU.Ch5

abbrev plug {M α : Type} (b : M) (x : α → M) : Option α → M :=
  fun o => Option.elim o b x

structure Theory (M I : Type) where
  D : ∀ α : Type, Set ((α → M) → Prop)
  count : ∀ (α : Type) [Finite α], (D α).Countable
  pull : ∀ {α β : Type} [Finite α] [Finite β] {P : (α → M) → Prop},
    P ∈ D α → ∀ f : α → β, (fun x : β → M => P (x ∘ f)) ∈ D β
  conj : ∀ {α : Type} [Finite α] {P Q : (α → M) → Prop},
    P ∈ D α → Q ∈ D α → (fun x => P x ∧ Q x) ∈ D α
  neg : ∀ {α : Type} [Finite α] {P : (α → M) → Prop},
    P ∈ D α → (fun x => ¬ P x) ∈ D α
  eq : ∀ {α : Type} [Finite α] (a b : α), (fun x : α → M => x a = x b) ∈ D α
  proj : ∀ {α β : Type} [Finite α] [Finite β] {P : (α ⊕ β → M) → Prop},
    P ∈ D (α ⊕ β) → (fun x : α → M => ∃ y : β → M, P (Sum.elim x y)) ∈ D α
  E : M → M → Prop
  equiv : Equivalence E
  defined : ∀ {α : Type} [Finite α] (a b : α), (fun x : α → M => E (x a) (x b)) ∈ D α
  tag : M → Option I
  invariant : ∀ {a b}, E a b → tag a = tag b
  complete : ∀ {a b}, (∀ Q ∈ D Unit,
    (∀ x y : M, E x y → (Q (fun _ => x) ↔ Q (fun _ => y))) →
    (Q (fun _ => a) ↔ Q (fun _ => b))) → tag a = tag b
  same : ∀ {a b i}, tag a = some i → tag b = some i → ∀ Q ∈ D Unit,
    (∀ x y : M, E x y → (Q (fun _ => x) ↔ Q (fun _ => y))) →
    (Q (fun _ => a) ↔ Q (fun _ => b))
  split : ∀ {α : Type} [Finite α] {P : (α → M) → Prop}, P ∈ D α →
    ∀ (s : Set α) (i : I),
    ∃ (n : ℕ) (L : Fin n → (s → M) → Prop) (R : Fin n → (↥(sᶜ) → M) → Prop),
    (∀ k, L k ∈ D s) ∧ (∀ k, R k ∈ D ↥(sᶜ)) ∧
    ∀ x : α → M, ∀ c : M, tag c = some i → (∀ a, E (x a) c ↔ a ∈ s) →
    (P x ↔ ∃ k, L k (fun a => x a.val) ∧ R k (fun a => x a.val))

variable {M I : Type} (T : Theory M I)

def Elementary (B : Set M) : Prop :=
  ∀ (α : Type) [Finite α] (P : (Option α → M) → Prop), P ∈ T.D (Option α) →
    ∀ x : α → M, (∀ a, x a ∈ B) → (∃ y, P (plug y x)) → ∃ y ∈ B, P (plug y x)

def ClassModel (c : M) (f : ℕ → M) : Prop :=
  Function.Injective f ∧ (∀ n, T.E (f n) c) ∧
  ∀ (α : Type) [Finite α] (P : (Option α → M) → Prop), P ∈ T.D (Option α) →
    ∀ x : α → ℕ, (∃ y, T.E y c ∧ P (plug y (f ∘ x))) →
      ∃ n, P (plug (f n) (f ∘ x))

def Agree {U V : Type} (f : U → M) (g : V → M) (e : U ≃ V) : Prop :=
  ∀ (α : Type) [Finite α] (P : (α → M) → Prop), P ∈ T.D α →
    ∀ x : α → U, P (f ∘ x) ↔ P (g ∘ e ∘ x)

def Iso {U V : Type} (f : U → M) (g : V → M) : Prop := ∃ e, Agree T f g e

end IU.Ch5
