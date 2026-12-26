import IU892MSets

/-! ZF with parameterized Separation and Replacement. No external subsets or class functions are admitted as schema instances. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

def Def1 (P : M → Prop) : Prop :=
  ∃ φ : L.Formula (M ⊕ Unit), ∀ x, φ.Realize (Sum.elim id (fun _ => x)) ↔ P x

def Def2 (P : M → M → Prop) : Prop :=
  ∃ φ : L.Formula ((M ⊕ Unit) ⊕ Unit), ∀ x y,
    φ.Realize (Sum.elim (Sum.elim id (fun _ => x)) (fun _ => y)) ↔ P x y

theorem D.one {P : (M ⊕ Unit → M) → Prop} (h : D P) :
    Def1 (fun x => P (Sum.elim id (fun _ => x))) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ, fun _ => hφ _⟩

theorem D.two {P : ((M ⊕ Unit) ⊕ Unit → M) → Prop} (h : D P) :
    Def2 (fun x y => P (Sum.elim (Sum.elim id (fun _ => x)) (fun _ => y))) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ, fun _ _ => hφ _⟩

structure ZF (M : Type u) [L.Structure M] : Prop where
  ext : ∀ {a b : M}, (∀ x, x ∈ₘ a ↔ x ∈ₘ b) → a = b
  empty : ∃ z : M, EmptySet z
  pair : ∀ a b : M, ∃ p, Double p a b
  union : ∀ a : M, ∃ u, ∀ x, x ∈ₘ u ↔ ∃ y, y ∈ₘ a ∧ x ∈ₘ y
  power : ∀ a : M, ∃ p, ∀ x, x ∈ₘ p ↔ Sub x a
  infinity : ∃ s : M, InductiveSet s
  foundation : ∀ a : M, (∃ x, x ∈ₘ a) → ∃ x, x ∈ₘ a ∧ ∀ y, y ∈ₘ x → ¬ y ∈ₘ a
  sep : ∀ a : M, ∀ P : M → Prop, Def1 P → ∃ b, ∀ x, x ∈ₘ b ↔ x ∈ₘ a ∧ P x
  repl : ∀ a : M, ∀ P : M → M → Prop, Def2 P →
    (∀ x, x ∈ₘ a → ∃! y, P x y) → ∃ b, ∀ y, y ∈ₘ b ↔ ∃ x, x ∈ₘ a ∧ P x y

end IU.SmallTests
