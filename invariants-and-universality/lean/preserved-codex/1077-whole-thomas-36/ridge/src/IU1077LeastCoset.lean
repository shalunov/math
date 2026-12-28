import IU1077FillingTorsion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G D : Type} [Group G] [Group D] (W : Alphabet G) (f : G →* D)
    {w : G} {C δ : ℕ} (hh : W.FourPoint δ) (line : W.LinearAxis w C)

theorem least_coset (hf : Surjective f) (x : D) (w : G) :
    ∃ z : G, x⁻¹*f z ∈ zpowers (f w) ∧
      ∀ u : G, x⁻¹*f u ∈ zpowers (f w) → W.d 1 z ≤ W.d 1 u := by
  have ex : ∃ n, ∃ z, x⁻¹*f z ∈ zpowers (f w) ∧ W.d 1 z = n := by
    obtain ⟨z,rfl⟩ := hf x
    exact ⟨_,z,by rw [inv_mul_cancel]; exact one_mem _,rfl⟩
  obtain ⟨z,hz,e⟩ := Nat.find_spec ex
  exact ⟨z,hz,fun u hu => e.le.trans (Nat.find_min' ex ⟨u,hu,rfl⟩)⟩

include hh line

theorem coset_gate {z : G} (m : ∀ t ∈ track w z, W.d 1 z ≤ W.d 1 t) (x : G) :
    W.proj w (x*z) x (x*z) ≤ W.slack w C δ := by
  have eq := W.proj_left w x z 1 z
  rw [mul_one] at eq
  rw [eq]
  by_contra! big
  have := W.projecting hh line big
  have := m _ (W.foot_on w z 1).1
  omega

/-- A side minimizing the lifted distance cannot be significantly
shortened in projection by changing one endpoint by a rotation. -/
theorem optimal_projection {x y : G} (best : ∀ r ∈ f.ker, W.d x y ≤ W.d (r*x) y)
    {n : ℕ} {a r : G} (hr : r ∈ wheel w n a) (kr : r ∈ f.ker) :
    W.proj w a x y ≤ W.proj w a (r*x) y + W.slack w C δ := by
  by_cases big : W.slack w C δ < W.proj w a x y
  · have t := W.long_track hh line big
    have f₁ := W.d_triangle (r*x) (W.foot w a (r*x)) (W.foot w a y)
    have f₂ := (best r kr).trans (W.d_triangle (r*x) (W.foot w a y) y)
    rw [W.d_symm (W.foot w a y) y] at f₂
    unfold proj at *
    rw [W.wheel_shift w n hr,W.d_left] at f₁
    rw [W.wheel_shift w n hr]
    omega
  omega

end
end IU1077.Alphabet
