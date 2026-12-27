import FSNames

/-! The two block coordinates of a matching are nondecreasing.
The occupied cells are the image of these coordinates, with no empty cells. -/
noncomputable section
namespace ToralAbC.Symbolic.Replacement
open Spacer Finset
open scoped Classical

structure Grid (k n m : ℕ) where
  row : Fin k → Fin n
  col : Fin k → Fin m
  rows : Monotone row
  cols : Monotone col

namespace Grid
variable {k n m : ℕ} (G : Grid k n m)

def point (i : Fin k) := (G.row i, G.col i)
abbrev Used := ↥(univ.image G.point)
def cell (i : Fin k) : G.Used := ⟨G.point i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
def group (c : G.Used) := univ.filter fun i => G.cell i = c

theorem mem_group (i : Fin k) (c : G.Used) : i ∈ G.group c ↔ G.cell i = c := by
  simp [group]

theorem occupied (c : G.Used) : (G.group c).Nonempty := by
  obtain ⟨i, _, h⟩ := mem_image.mp c.property
  exact ⟨i, (G.mem_group i c).mpr (Subtype.ext h)⟩

theorem mass : ∑ c : G.Used, (G.group c).card = k := by
  simpa [group] using sum_card_fiberwise_eq_card_filter (univ : Finset (Fin k)) univ G.cell

theorem chain {i j : Fin k} (h : i ≤ j) : (G.cell i).val ≤ (G.cell j).val :=
  ⟨G.rows h, G.cols h⟩

theorem comparable (c d : G.Used) : c.val ≤ d.val ∨ d.val ≤ c.val := by
  obtain ⟨i, hi⟩ := G.occupied c
  obtain ⟨j, hj⟩ := G.occupied d
  rw [← (G.mem_group _ _).mp hi, ← (G.mem_group _ _).mp hj]
  exact (le_total i j).imp (fun h => G.chain h) (fun h => G.chain h)

theorem count : Fintype.card G.Used ≤ n + m - 1 := by
  let rank : G.Used → Fin (n + m - 1) :=
    fun c => ⟨c.val.1.val + c.val.2.val, by omega⟩
  have hinj : Function.Injective rank := by
    intro c d h
    have eq : c.val.1.val + c.val.2.val = d.val.1.val + d.val.2.val :=
      congrArg Fin.val h
    apply Subtype.ext
    rcases G.comparable c d with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      exact Prod.ext (by omega) (by omega)
  simpa using Fintype.card_le_of_injective rank hinj

def first (c : G.Used) := (G.group c).min' (G.occupied c)
def last (c : G.Used) := (G.group c).max' (G.occupied c)

theorem first_mem (c : G.Used) : G.first c ∈ G.group c := min'_mem _ _
theorem last_mem (c : G.Used) : G.last c ∈ G.group c := max'_mem _ _

theorem bounds (c : G.Used) {i : Fin k} (hi : i ∈ G.group c) :
    G.first c ≤ i ∧ i ≤ G.last c := ⟨min'_le _ _ hi, le_max' _ _ hi⟩

theorem ordered {c d : G.Used} (h : c ≠ d) :
    G.last c < G.first d ∨ G.last d < G.first c := by
  by_contra! bad
  have h₁ := G.chain bad.1
  have h₂ := G.chain bad.2
  rw [(G.mem_group _ _).mp (G.first_mem d), (G.mem_group _ _).mp (G.last_mem c)] at h₁
  rw [(G.mem_group _ _).mp (G.first_mem c), (G.mem_group _ _).mp (G.last_mem d)] at h₂
  exact h (Subtype.ext (le_antisymm h₂ h₁))

end Grid
end ToralAbC.Symbolic.Replacement
