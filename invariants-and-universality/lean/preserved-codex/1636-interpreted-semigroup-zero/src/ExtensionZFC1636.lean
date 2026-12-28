import ExtensionChoice1636

/-! The single membership structure and its first-order schemes.
No countable completeness assumption on the ultrafilter. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV IU1632
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

structure ZFC : Prop where
  extensional : ∀ a b : Obj U, (∀ t : Obj U, t ∈ a ↔ t ∈ b) → a = b
  empty_set : ∃ a : Obj U, ∀ y, y ∉ a
  pairing : ∀ a b : Obj U, ∃ c : Obj U, ∀ x, x ∈ c ↔ x = a ∨ x = b
  unions : ∀ a : Obj U, ∃ b : Obj U, ∀ z, z ∈ b ↔ ∃ x ∈ a, z ∈ x
  powers : ∀ a : Obj U, ∃ b : Obj U, ∀ x, x ∈ b ↔ Sub x a
  infinite : ∃ a : Obj U, Inductive a
  regular : ∀ a : Obj U, (∃ b, b ∈ a) → ∃ y ∈ a, ∀ z ∈ y, z ∉ a
  choose : ∀ a : Obj U, (∀ x ∈ a, ∃ y, y ∈ x) →
    ∃ b G : Obj U, Arr G a b ∧ ∀ x ∈ a, ∃ y ∈ x, Edge G x y
  sep : ∀ {n} (f : SetFormula (n+1)) (v : Fin n → Obj U) (a : Obj U),
    ∃ b : Obj U, ∀ x, x ∈ b ↔ x ∈ a ∧ sat U f (Fin.cons x v)
  replace : ∀ {n} (f : SetFormula (n+2)) (v : Fin n → Obj U) (a : Obj U),
    (∀ x ∈ a, ∃! y, sat U f (Fin.cons y (Fin.cons x v))) →
    ∃ b : Obj U, ∀ y, y ∈ b ↔ ∃ x ∈ a, sat U f (Fin.cons y (Fin.cons x v))

theorem zfc : ZFC U where
  extensional := fun _ _ => ext U
  empty_set := ⟨null U,not_null U⟩
  pairing := fun a b => ⟨adj a (adj b (null U)),fun x => by
    rw [mem_adj,mem_adj,or_iff_left (not_null U x)]⟩
  unions := union_set U
  powers := fun a => ⟨power a,mem_power U a⟩
  infinite := ⟨omega U,infinity U⟩
  regular := foundation U
  choose := choice U
  sep := separation U
  replace := replacement U

end IU.Model1636.Extension
