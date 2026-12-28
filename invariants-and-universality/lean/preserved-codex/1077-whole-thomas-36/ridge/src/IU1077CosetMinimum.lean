import IU1077ShortRectangle
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G D : Type} [Group G] [Group D] (W : Alphabet G) (f : G →* D)
    {w z : G} {x : D} (mem : x⁻¹*f z ∈ zpowers (f w))
    (least : ∀ u : G, x⁻¹*f u ∈ zpowers (f w) → W.d 1 z ≤ W.d 1 u)

include mem least

theorem on_coset (t : G) (ht : t ∈ track w z) : W.d 1 z ≤ W.d 1 t := by
  have l : f (z⁻¹*t) ∈ zpowers (f w) := by
    obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (show z⁻¹*t ∈ zpowers w from ht)
    rw [← hi,map_zpow]
    exact zpow_mem (mem_zpowers _) _
  have := (zpowers _).mul_mem mem l
  rw [map_mul,map_inv,← mul_assoc,mul_inv_cancel_right] at this
  exact least _ this

theorem best_side (u : G) (s : G) (hs : s ∈ f.ker) :
    W.d u (u*z) ≤ W.d (s*u) (u*z) := by
  have t : x⁻¹*f ((s*u)⁻¹*(u*z)) ∈ zpowers (f w) := by
    rw [map_mul,map_inv,map_mul,MonoidHom.mem_ker.mp hs,one_mul,map_mul,inv_mul_cancel_left]
    exact mem
  have h := least _ t
  rw [← W.d_left (s*u) 1 ((s*u)⁻¹*(u*z)),mul_one,mul_inv_cancel_left] at h
  rwa [W.length_translate]

theorem best_side' (u : G) (s : G) (hs : s ∈ f.ker) :
    W.d (u*z) u ≤ W.d (s*(u*z)) u := by
  have h := W.best_side f mem least u s⁻¹ (f.ker.inv_mem hs)
  rw [← W.d_left s (s⁻¹*u),mul_inv_cancel_left] at h
  rwa [W.d_symm,W.d_symm (s*(u*z))]

end
end IU1077.Alphabet
