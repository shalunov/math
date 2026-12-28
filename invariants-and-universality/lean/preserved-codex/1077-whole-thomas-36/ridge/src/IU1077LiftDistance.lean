import IU1077BendCost
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G D : Type} [Group G] [Group D] {W : Alphabet G} {V : Alphabet D}
  {f : G →* D} {w : G} {C δ : ℕ}

def Projects (W : Alphabet G) (V : Alphabet D) (f : G →* D) :=
  ∀ k : ℕ, V.ball k = f '' W.ball k

variable (pr : W.Projects V f)
include pr

theorem project_le (x y : G) : V.d (f x) (f y) ≤ W.d x y := by
  rw [V.d_le,pr,← map_inv,← map_mul]
  exact mem_image_of_mem _ (W.d_ball ..)

theorem lift_from (x : G) (y : D) : ∃ z, f z = y ∧ W.d x z = V.d (f x) y := by
  have t := V.d_ball (f x) y
  rw [pr] at t
  obtain ⟨b,hb,eb⟩ := t
  have e : f (x*b) = y := by rw [map_mul,eb,mul_inv_cancel_left]
  refine ⟨_,e,le_antisymm (W.d_le.mpr (by rwa [inv_mul_cancel_left])) ?_⟩
  simpa only [e] using project_le pr x (x*b)

theorem split_lift {x y u : G} (opt : W.d x y = V.d (f x) (f y))
    (split : W.d x u + W.d u y = W.d x y) :
    W.d x u = V.d (f x) (f u) ∧ W.d u y = V.d (f u) (f y) ∧
      V.d (f x) (f u) + V.d (f u) (f y) = V.d (f x) (f y) := by
  have := project_le pr x u
  have := project_le pr u y
  have := V.d_triangle (f x) (f u) (f y)
  omega

theorem lift_best {x y : G} (opt : W.d x y = V.d (f x) (f y)) (s : G) (hs : s ∈ f.ker) :
    W.d x y ≤ W.d (s*x) y := by
  rw [opt]
  simpa only [map_mul,MonoidHom.mem_ker.mp hs,one_mul] using project_le pr (s*x) y

omit pr in
theorem track_diameter (V : Alphabet D) (fin : IsOfFinOrder (f w)) :
    ∃ M : ℕ, ∀ a x y : G, x ∈ track w a → y ∈ track w a → V.d (f x) (f y) ≤ M := by
  have t := Set.finite_coe_iff.mp (show Finite (zpowers (f w) : Set D) from fin.finite_zpowers)
  obtain ⟨M,hM⟩ := (t.image (V.d 1)).bddAbove
  refine ⟨M,?_⟩
  intro a x y hx hy
  have m : x⁻¹*y ∈ zpowers w := by
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using
      (zpowers w).mul_mem ((zpowers w).inv_mem hx) hy
  obtain ⟨i,e⟩ := mem_zpowers_iff.mp m
  rw [← V.d_left (f x)⁻¹,inv_mul_cancel,← map_inv,← map_mul,← e,map_zpow]
  exact hM (mem_image_of_mem _ (show (f w)^i ∈ zpowers (f w) from zpow_mem (mem_zpowers _) _))

end
end IU1077.Alphabet
