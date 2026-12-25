import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat

/-! Theorem 9.8.1. Coordinates for the space X and the tests N_s.
Each discrete row is enumerated bijectively, so the source has the usual
Baire topology, as does the target. -/
namespace InvariantsUniversality.DoubleLarge
noncomputable section

abbrev B := ℕ → ℕ
abbrev Row (n : ℕ) := {F : Finset ℕ // F.card ≤ n + 1}

def alphabet (n : ℕ) : ℕ ≃ Row n := by
  let singletonRow : ℕ → Row n := fun k => ⟨{k}, by simp⟩
  letI : Infinite (Row n) := Infinite.of_injective singletonRow (by
    intro i j h
    simpa [singletonRow] using congrArg Subtype.val h)
  exact Classical.choice (inferInstance : Nonempty (ℕ ≃ Row n))

def row (s : B) (n : ℕ) : Finset ℕ := (alphabet n (s n)).val

theorem row_card (s : B) (n : ℕ) : (row s n).card ≤ n + 1 :=
  (alphabet n (s n)).property

def Tail (s t : B) := ∃ m : ℕ, ∀ n ≥ m, s n = t n

def Catches (s y : B) := ∃ m : ℕ, ∀ n ≥ m, y n ∈ row s n

end
end InvariantsUniversality.DoubleLarge
