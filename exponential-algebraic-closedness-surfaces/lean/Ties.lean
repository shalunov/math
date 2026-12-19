module
public import Advances
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.Tropical

/-- Exact tied scores with all losing inequalities preserved.
The correction has bounded norm even after multiplication by the log scale.
No assumption of existence of an exactly tied point in the cell. -/
theorem exact_ties {E F I J T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [Finite I] [Finite J] (a : I → E →L[ℝ] ℝ) (b : I → ℝ) (A : E →L[ℝ] F) (d : F)
    (g : J → E →L[ℝ] ℝ) (c : J → ℝ)
    (L : Filter T) [L.NeBot] (l : T → ℝ) (x : T → E)
    (large : Tendsto l L atTop)
    (cell : ∀ᶠ t in L, x t ∈ polyhedron a b)
    (M : ℝ) (small : ∀ᶠ t in L, l t * ‖A (x t)-d‖ ≤ M)
    (gap : ∀ j, Tendsto (fun t => l t * (g j (x t)-c j)) L atTop) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in L, ∃ y ∈ polyhedron a b,
      A y = d ∧ ‖l t • (x t-y)‖ ≤ D ∧ ∀ j, c j < g j y := by
  have pos : ∀ᶠ t in L, 0 < l t := large.eventually (eventually_gt_atTop 0)
  have hM : 0 ≤ M := by
    obtain ⟨t,ht,hh⟩ := (pos.and small).exists
    exact le_trans (by positivity) hh
  have approx : ∀ ε : ℝ, 0 < ε → ∃ z ∈ polyhedron a b, ‖A z-d‖ ≤ ε := by
    intro ε he
    obtain ⟨t,ht,hh,hs,hc⟩ := (pos.and ((large.eventually (eventually_ge_atTop
      (M/ε))).and (small.and cell))).exists
    exact ⟨x t,hc,le_of_mul_le_mul_left (hs.trans ((div_le_iff₀ he).mp hh)) ht⟩
  obtain ⟨_,D,hD,h⟩ := hoffman a b A d approx
  refine ⟨D*M,mul_nonneg hD.le hM,?_⟩
  have hg : ∀ᶠ t in L, ∀ j, ‖g j‖ * (D*M) < l t * (g j (x t)-c j) := by
    rw [Filter.eventually_all]
    exact fun j => (gap j).eventually (eventually_gt_atTop _)
  filter_upwards [pos,cell,small,hg] with t ht hx hs hh
  obtain ⟨y,hy,he,hd⟩ := h _ hx
  have hb : ‖l t • (x t-y)‖ ≤ D*M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_left hd ht.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs hD.le
  refine ⟨y,hy,he,hb,?_⟩
  intro j
  have hg' := ((g j).le_opNorm (l t • (x t-y))).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have hl := lt_of_le_of_lt hg' (hh j)
  rw [map_smul,map_sub,smul_eq_mul,Real.norm_eq_abs] at hl
  have hn := lt_of_le_of_lt (le_abs_self _) hl
  have hlt := lt_of_mul_lt_mul_left hn ht.le
  linarith only [hlt]
end EAC.Tropical
end
