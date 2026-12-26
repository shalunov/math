import KoebeWork.Develop
import KoebeWork.Separation
import KoebeWork.Surround

namespace PlanarHost.PackingData

universe u

/-- Integrate the triangles, including the marked outer face with the opposite
orientation, and exclude any additional contacts by signed crossing counts. -/
theorem realize {V : Type u} [Fintype V] {G : SimpleGraph V} {a b c : V}
    (P : PackingData G a b c) {r : V → ℝ} (hr : P.Balanced r) :
    ∃ x y : V → ℝ,
      (∀ i j, i ≠ j → (r i + r j)^2 ≤ (x i - x j)^2 + (y i - y j)^2) ∧
      (∀ i j, G.Adj i j ↔ (x i - x j)^2 + (y i - y j)^2 = (r i + r j)^2) ∧
      ∀ i, i ≠ a → i ≠ b → i ≠ c →
        ContactCycle (G.induce (G.neighborSet i)) ∧
          ∀ u v : ℝ, ∃ j : G.neighborSet i, u * (x j - x i) + v * (y j - y i) ≤ 0 := by
  obtain ⟨s,hs⟩ := P.frame hr
  obtain ⟨z,hz⟩ := hs.develop hr.1
  let x := fun i => (z i).re
  let y := fun i => (z i).im
  have he (i j : V) (h : G.Adj i j) :
      (x i-x j)^2+(y i-y j)^2 = (r i+r j)^2 := by
    rw [add_comm (r i) (r j)]
    exact length_sq hr.1 hz j i h.symm
  have ho : Sep.Oriented P x y := hs.orientation hr.1 hz
  refine ⟨x,y,?_,?_,fun i ha hb hc =>
    ⟨P.link_contact (P.integrates ℤ) i,P.surround x y ho i ha hb hc⟩⟩
  · intro i j h
    by_cases e : G.Adj i j
    · exact (he i j e).ge
    exact (P.separation x y r hr.1 he ho h e).le
  · intro i j
    refine ⟨he i j, fun eq => ?_⟩
    by_cases h : i = j
    · subst j
      have hp := pow_pos (add_pos (hr.1 i) (hr.1 i)) 2
      rw [← eq, sub_self, sub_self] at hp
      norm_num at hp
    by_contra hn
    exact (P.separation x y r hr.1 he ho h hn).ne' eq

end PlanarHost.PackingData
