import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Nat.Pairing

/-! §3.3.2. Actual vertices and finite paths inside the induced graph. -/
namespace InvariantsUniversality.CountArity
open Set
open scoped Classical
universe u

abbrev Cantor := ℕ → Bool
abbrev Row := ℕ → Option Cantor

def read (r : Row) : Set Cantor := {x | ∃ i, r i = some x}

def Comp (s t : Set Cantor) : Prop := s ≠ t ∧ (s ⊆ t ∨ t ⊆ s)

theorem comp_symm {s t : Set Cantor} (h : Comp s t) : Comp t s := ⟨h.1.symm,h.2.symm⟩

theorem comp_irrefl (s : Set Cantor) : ¬Comp s s := fun h => h.1 rfl

def width (r : Cantor) (n : ℕ) := 2*n+2+if r n then 1 else 0

abbrev Idx (r : Cantor) := (n : ℕ) × Fin (width r n)

variable {A : Type u}

def component (R : A → A → Prop) (S : Set A) (x : A) : Set A :=
  {y | Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ R a b) x y}

def HasSize (R : A → A → Prop) (S : Set A) (k : ℕ) : Prop :=
  ∃ x ∈ S, Nonempty (Fin k ≃ ↥(component R S x))

noncomputable def color (R : A → A → Prop) (S : Set A) (n : ℕ) : Bool :=
  decide (HasSize R S (2*n+3))

theorem color_true (R : A → A → Prop) (S : Set A) (n : ℕ) :
    color R S n = true ↔ HasSize R S (2*n+3) := by
  simp only [color, decide_eq_true_iff]

end InvariantsUniversality.CountArity
