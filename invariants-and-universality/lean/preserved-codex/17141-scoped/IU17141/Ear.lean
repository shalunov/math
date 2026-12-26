import IU17141.Triangulation

/-! Alternating ears inside each fresh cycle (planar-bounded-hosts.tex, lines 42–47).
The cycle runs forward around the polygon. A diagonal occurs in both directions,
once in each of its two incident triangles. -/

namespace PlanarHost

variable {m : ℕ}

private def sortedEar (i j k : Fin m) : Prop :=
  i < j ∧ j < k ∧ ((j.val = i.val + 1 ∧ i.val + k.val + 1 = m) ∨
    (k.val = j.val + 1 ∧ i.val + k.val = m))

/-- Cyclically ordered vertices of one triangle cut off by alternating ends. -/
def ear (i j k : Fin m) : Prop :=
  sortedEar i j k ∨ sortedEar j k i ∨ sortedEar k i j

theorem ear_rotate {i j k : Fin m} (h : ear i j k) : ear j k i := by
  rcases h with h | h | h
  · exact .inr (.inr h)
  · exact .inl h
  · exact .inr (.inl h)

private theorem succChar (i j : Fin m) :
    faceSucc i = j ↔ j.val = i.val + 1 ∨ (j.val = 0 ∧ i.val + 1 = m) := by
  rw [Fin.ext_iff]
  unfold faceSucc
  split <;> dsimp <;> omega

theorem ear_edge {i j k : Fin m} (h : ear i j k) : zig i j ∧ faceSucc j ≠ i := by
  simp only [zig, ne_eq, succChar]
  unfold ear sortedEar at h
  omega

theorem ear_boundary {i j k : Fin m} (h : ear i j k) :
    faceSucc i = j ∨ faceSucc j = k ∨ faceSucc k = i := by
  simp only [succChar]
  unfold ear sortedEar at h
  omega

/-- On an oriented edge the sum of endpoint indices determines the third
vertex. Sums below `m-1` or above `m` occur only along the forward boundary. -/
private theorem completeEar (hm : 3 ≤ m) (i j : Fin m) (h : zig i j) (hn : faceSucc j ≠ i) :
    ∃ k, ear i j k := by
  simp only [zig, ne_eq, succChar] at h hn
  by_cases h₁ : i.val + j.val + 1 < m
  · refine ⟨⟨m - 1 - i.val, by omega⟩, .inl ?_⟩
    simp only [sortedEar, Fin.lt_def]
    omega
  by_cases h₂ : m < i.val + j.val
  · refine ⟨⟨m - j.val, by omega⟩, .inr (.inr ?_)⟩
    simp only [sortedEar, Fin.lt_def]
    omega
  by_cases h₃ : i.val + j.val = m
  · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    by_cases hlt : i < j
    · right; right
      simp only [sortedEar, Fin.lt_def]
      omega
    · right; left
      simp only [sortedEar, Fin.lt_def]
      omega
  · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
    by_cases hlt : i < j
    · left
      simp only [sortedEar, Fin.lt_def, true_and]
      omega
    · right; left
      simp only [sortedEar, Fin.lt_def, true_and]
      omega

theorem ear_unique (hm : 3 ≤ m) (i j : Fin m) (h : zig i j) (hn : faceSucc j ≠ i) :
    ∃! k, ear i j k := by
  obtain ⟨k, hk⟩ := completeEar hm i j h hn
  refine ⟨k, hk, ?_⟩
  intro l hl
  unfold ear sortedEar at hk hl
  omega

theorem ear_outer (hm : 3 ≤ m) :
    ear (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ⟨m-1, by omega⟩ := by
  left
  simp only [sortedEar, Fin.lt_def, true_and]
  omega

end PlanarHost
