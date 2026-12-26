import KoebeWork.Base

/-! Interior centers have a neighbor in each closed half-plane.
If one projection were positive at every neighbor, the transverse slope
would strictly increase when going to the next triangular face. -/
namespace PlanarHost.PackingData
open SimpleGraph Finset
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V} {a b c : V}

theorem surround [Finite V] (P : PackingData G a b c) (x y : V → ℝ)
    (hor : ∀ i j k, P.t i j k →
      (P.Outer i j k → (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i) < 0) ∧
      (¬ P.Outer i j k → 0 < (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)))
    (i : V) (ha : i ≠ a) (hb : i ≠ b) (hc : i ≠ c) (u v : ℝ) :
    ∃ j : G.neighborSet i, u * (x j - x i) + v * (y j - y i) ≤ 0 := by
  let := Fintype.ofFinite V
  let A (j : V) := u * (x j-x i) + v * (y j-y i)
  let B (j : V) := u * (y j-y i) - v * (x j-x i)
  by_contra! hn
  have pos (j : V) (h : G.Adj i j) : 0 < A j := hn ⟨j,h⟩
  obtain ⟨z,hz⟩ := mem_support_of_reachable ha (P.connected i a)
  obtain ⟨j,hj,hmax⟩ := exists_max_image (univ.filter (G.Adj i)) (fun j => B j/A j)
    ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩⟩
  have hij := (mem_filter.mp hj).2
  obtain ⟨k,ht⟩ := (P.unique i j hij).exists
  have hik := (P.edge _ _ _ (P.cyclic _ _ _ (P.cyclic _ _ _ ht))).symm
  have harea := (hor i j k ht).2 (by
    rintro (⟨e,_⟩|⟨e,_⟩|⟨e,_⟩)
    · exact ha e
    · exact hb e
    · exact hc e)
  have hp : 0 < u^2+v^2 := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        have h := pos j hij
        simp [A,hu,hv] at h
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr hv)
    · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr hu) (sq_nonneg _)
  apply (hmax k (mem_filter.mpr ⟨mem_univ _,hik⟩)).not_gt
  apply (div_lt_div_iff₀ (pos j hij) (pos k hik)).mpr
  apply sub_pos.mp
  have hid : B k * A j - B j * A k =
      (u^2+v^2) * ((x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)) := by unfold A B; ring
  rw [hid]
  exact mul_pos hp harea

end PlanarHost.PackingData
