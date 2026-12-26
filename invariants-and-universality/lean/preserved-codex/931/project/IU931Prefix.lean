import IU931Forward

/-! Connectivity under finite prefix changes for the initial G₀ map. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open JPCube (Cantor)

def overwrite (a : ℕ) (b : Fin a → Bool) (x : Cantor) : Cantor :=
  fun j => if h : j < a then b ⟨j, h⟩ else x j

theorem continuous_overwrite (a : ℕ) (b : Fin a → Bool) : Continuous (overwrite a b) := by
  apply continuous_pi
  intro j
  by_cases hj : j < a
  · simp only [overwrite, dite_eq_left hj]
    exact continuous_const
  · simp only [overwrite, dite_eq_right hj]
    exact continuous_apply j

universe u w
variable {G : Type w} [Group G] {X : Type u} [MulAction G X]

/-- To change bit a, first put the prescribed prefix s a on both sides
using the shorter connections. Then one edge suffices in either direction. -/
theorem prefix_orbit {φ : Cantor → X} (s : ℕ → Cantor)
    (edge : ∀ (n : ℕ) (x y : Cantor), (∀ j < n, x j = s n j) →
      x n = false → y n = true → (∀ j, j ≠ n → x j = y j) → orbitRel G (φ x) (φ y))
    (a : ℕ) (x y : Cantor) (same : ∀ j ≥ a, x j = y j) :
    orbitRel G (φ x) (φ y) := by
  induction a generalizing x y with
  | zero =>
    rw [show x = y from funext fun j => same j (Nat.zero_le _)]
  | succ a ih =>
    by_cases eq : x a = y a
    · apply ih
      intro j hj
      rcases hj.eq_or_lt with rfl | h
      · exact eq
      · exact same j h
    let f := overwrite a (fun j => s a j.val)
    have before (z : Cantor) (j : ℕ) (hj : j < a) : f z j = s a j := dite_eq_left hj
    have after (z : Cantor) (j : ℕ) (hj : a ≤ j) : f z j = z j := dite_eq_right (not_lt.mpr hj)
    have diff (j : ℕ) (hj : j ≠ a) : f x j = f y j := by
      rcases lt_or_gt_of_ne hj with h | h
      · rw [before x j h, before y j h]
      · rw [after x j h.le, after y j h.le, same j h]
    refine (orbitRel G).trans (ih x (f x) fun j h => (after x j h).symm)
      ((orbitRel G).trans ?_ (ih (f y) y (after y)))
    have ne : f x a ≠ f y a := by rwa [after x a le_rfl, after y a le_rfl]
    cases hx : f x a <;> cases hy : f y a
    · exact (ne (hx.trans hy.symm)).elim
    · exact edge a _ _ (before x) hx hy diff
    · exact (orbitRel G).symm (edge a _ _ (before y) hy hx fun j h => (diff j h).symm)
    · exact (ne (hx.trans hy.symm)).elim

end InvariantsUniversality.ProductsAndOrbit931
