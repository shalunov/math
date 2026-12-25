import CubeRootTargets
import Solution.Coverage

/-! Link the all-sets result to the finite-set statement with the original normalization. -/
noncomputable section
namespace CubeRoot

theorem cover_eq {n : ℕ} (w : X n → ℝ) (A : X n) :
    cover w A = Cube.coverage w A := by
  unfold cover Cube.coverage
  apply Finset.sum_congr rfl
  intro E _
  by_cases h : Disjoint A E
  · simp [h, Cube.hit, Finset.disjoint_iff_inter_eq_empty.mp h]
  · have he := Finset.not_disjoint_iff_nonempty_inter.mp h
    simp [h, Cube.hit, he]

theorem allSets : theorem1 := by
  intro n hn f hf
  have hcard : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  obtain ⟨w, hw, h⟩ :=
    Cube.all_sets f hcard hf.1 (fun _ _ h => hf.2.1 h) hf.2.2
  exact ⟨w, hw, fun A => by simpa only [cover_eq, root, Fintype.card_fin] using h A⟩

end CubeRoot
