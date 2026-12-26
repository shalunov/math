import IU1077LiftFinite
set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077.Alphabet
noncomputable section
open Subgroup Set Function

variable {G H : Type} [Group G] [Group H] (W : Alphabet G)

def project (f : G →* H) (h : Surjective f) : Alphabet H where
  S := f '' W.S
  generates := by
    rw [← MonoidHom.map_closure,W.generates,Subgroup.map_top,MonoidHom.range_eq_top.mpr h]
  finite := W.finite.image _

theorem project_ball (f : G →* H) (h : Surjective f) (n : ℕ) :
    (W.project f h).ball n = f '' W.ball n := by
  have hl : (W.project f h).letters = f '' W.letters := by
    simp [letters,project,image_union,← Set.image_inv_eq_inv,image_image]
  rw [ball,hl,ball,Set.image_pow]

def d (u v : G) : ℕ := Nat.find (W.exhaust (u⁻¹*v))

theorem d_ball (u v : G) : u⁻¹*v ∈ W.ball (W.d u v) := Nat.find_spec (W.exhaust (u⁻¹*v))

theorem d_le {u v : G} {k : ℕ} : W.d u v ≤ k ↔ u⁻¹*v ∈ W.ball k :=
  ⟨fun h => W.mono h (W.d_ball _ _),Nat.find_min' (W.exhaust (u⁻¹*v))⟩

theorem d_zero {u v : G} : W.d u v = 0 ↔ u = v := by
  rw [← Nat.le_zero,W.d_le,ball,pow_zero,mem_one,inv_mul_eq_one]

theorem d_left (g u v : G) : W.d (g*u) (g*v) = W.d u v := by
  unfold d
  simp only [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem d_symm (u v : G) : W.d u v = W.d v u := by
  suffices a : ∀ x y, W.d x y ≤ W.d y x from le_antisymm (a u v) (a v u)
  intro x y
  rw [W.d_le]
  simpa using W.ball_inv (W.d_ball y x)

theorem d_triangle (u v w : G) : W.d u w ≤ W.d u v + W.d v w := by
  rw [W.d_le]
  simpa [mul_assoc] using W.ball_mul (W.d_ball u v) (W.d_ball v w)

/-- Split an actual shortest spelling, at every integral distance. -/
theorem geodesic (u v : G) (i j : ℕ) (h : W.d u v = i+j) :
    ∃ x, W.d u x = i ∧ W.d x v = j := by
  have hw := W.d_ball u v
  rw [h,ball,pow_add] at hw
  obtain ⟨a,ha,b,hb,he⟩ := mem_mul.mp hw
  have h₁ : W.d u (u*a) ≤ i := W.d_le.mpr (by rw [inv_mul_cancel_left]; exact ha)
  have h₂ : W.d (u*a) v ≤ j := W.d_le.mpr (by
    rw [mul_inv_rev,mul_assoc,← he,inv_mul_cancel_left]; exact hb)
  have h₃ := W.d_triangle u (u*a) v
  exact ⟨u*a,by omega,by omega⟩

theorem midpoint (u v : G) :
    ∃ x, W.d x u ≤ (W.d u v+1)/2 ∧ W.d x v ≤ (W.d u v+1)/2 := by
  obtain ⟨x,hx,hx'⟩ := W.geodesic u v (W.d u v/2) ((W.d u v+1)/2) (by omega)
  rw [W.d_symm u x] at hx
  exact ⟨x,by omega,hx'.le⟩

def FourPoint (δ : ℕ) : Prop :=
  ∀ x y z t : G, W.d x y + W.d z t ≤
    max (W.d x z + W.d y t) (W.d x t + W.d y z) + 2*δ

end
end IU1077.Alphabet
