import IU1077Kazhdan
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option autoImplicit false
open scoped Classical InnerProductSpace
namespace IU1077
noncomputable section
open Submodule Set
variable {D V : Type} [Group D] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def fixedVectors (ρ : D →* V ≃ₗᵢ[ℂ] V) : Submodule ℂ V where
  carrier := {v | ∀ d, ρ d v = v}
  add_mem' := by
    intro x y hx hy d
    rw [map_add,hx d,hy d]
  zero_mem' d := map_zero _
  smul_mem' := by
    intro c v hv d
    rw [map_smul,hv d]

theorem fixed_closed (ρ : D →* V ≃ₗᵢ[ℂ] V) :
    IsClosed (fixedVectors ρ : Set V) := by
  have he : (fixedVectors ρ : Set V) = ⋂ d, {v | ρ d v = v} := by
    ext v
    rw [mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun d => isClosed_eq (ρ d).continuous continuous_id

theorem preserves_orth (ρ : D →* V ≃ₗᵢ[ℂ] V) (d : D) {v : V}
    (hv : v ∈ (fixedVectors ρ)ᗮ) : ρ d v ∈ (fixedVectors ρ)ᗮ := by
  intro u hu
  have he : ρ d u = u := hu d
  calc
    ⟪u,ρ d v⟫_ℂ = ⟪ρ d u,ρ d v⟫_ℂ := by rw [he]
    _ = 0 := ((ρ d).inner_map_map _ _).trans (hv u hu)

def onOrth (ρ : D →* V ≃ₗᵢ[ℂ] V) :
    D →* (fixedVectors ρ)ᗮ ≃ₗᵢ[ℂ] (fixedVectors ρ)ᗮ where
  toFun d := {
    toLinearEquiv := {
      toFun v := ⟨ρ d v.val,preserves_orth ρ d v.property⟩
      invFun v := ⟨ρ d⁻¹ v.val,preserves_orth ρ d⁻¹ v.property⟩
      left_inv := by
        intro v
        apply Subtype.ext
        change (ρ d⁻¹ * ρ d) v.val = v.val
        rw [← map_mul,inv_mul_cancel,map_one]
        rfl
      right_inv := by
        intro v
        apply Subtype.ext
        change (ρ d * ρ d⁻¹) v.val = v.val
        rw [← map_mul,mul_inv_cancel,map_one]
        rfl
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    norm_map' v := (ρ d).norm_map v.val }
  map_one' := LinearIsometryEquiv.ext fun v => Subtype.ext
    (show ρ 1 v.val = v.val by rw [map_one]; rfl)
  map_mul' a b := LinearIsometryEquiv.ext fun v => Subtype.ext
    (show ρ (a*b) v.val = ρ a (ρ b v.val) by rw [map_mul]; rfl)

/-- Quantitative consequence of a Kazhdan pair, obtained by applying it to
the orthogonal complement of the closed fixed-vector subspace. -/
theorem close_invariant (h : Kazhdan D) (δ : ℝ) (hd : 0 < δ) :
    ∃ (S : Finset D) (ε : ℝ), 0 < ε ∧
      ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
        (ρ : D →* W ≃ₗᵢ[ℂ] W) (v : W),
        (∀ d ∈ S, ‖ρ d v - v‖ < ε) → ∃ w, ‖v - w‖ < δ ∧ ∀ d, ρ d w = w := by
  obtain ⟨S,ε,he,hk⟩ := h
  refine ⟨S,ε*δ,mul_pos he hd,?_⟩
  intro W nw iw cw ρ v hv
  have : IsClosed (fixedVectors ρ : Set W) := fixed_closed ρ
  have : CompleteSpace (fixedVectors ρ) := IsClosed.completeSpace_coe
  have : IsClosed ((fixedVectors ρ)ᗮ : Set W) := isClosed_orthogonal _
  have : CompleteSpace ((fixedVectors ρ)ᗮ) := IsClosed.completeSpace_coe
  let w := (fixedVectors ρ).starProjection v
  have hw : ∀ d, ρ d w = w := ((fixedVectors ρ).orthogonalProjectionOnto v).property
  refine ⟨w,?_,hw⟩
  let u : (fixedVectors ρ)ᗮ := ⟨v - w,sub_starProjection_mem_orthogonal v⟩
  by_contra! ht
  have hpu : 0 < ‖u‖ := hd.trans_le ht
  have hu (d : D) (hs : d ∈ S) : ‖onOrth ρ d u - u‖ < ε * ‖u‖ := by
    change ‖ρ d (v - w) - (v - w)‖ < _
    rw [map_sub,hw,sub_sub_sub_cancel_right]
    exact (hv d hs).trans_le (mul_le_mul_of_nonneg_left ht he.le)
  obtain ⟨z,hz,hfz⟩ := hk _ (onOrth ρ) u (norm_pos_iff.mp hpu) hu
  have hfix : z.val ∈ fixedVectors ρ := fun d => congrArg Subtype.val (hfz d)
  exact hz (Subtype.ext (inner_self_eq_zero.mp (z.property z.val hfix)))

end
end IU1077
