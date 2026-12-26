import Block
import Clarkson

/-! The Clarkson inequality for the real weighted face norm before completion. -/

namespace IU179

open InvariantsUniversality.Omission

variable {ι : Type*} (D : Finset ι → Prop) (hD : ∀ ⦃s t⦄, s ⊆ t → D t → D s)
  (hsing : ∀ i, D {i}) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (p : ℝ) (hp : 2 < p)

include hD hp in
private theorem lengthClarkson (m : AddGroupNorm ℝ)
    (hm : ∀ z : ι →₀ ℝ, Packing.squares m w z = fun i => (w i * z i) ^ 2)
    (x y : ι →₀ ℝ) :
    Packing.length D m w p ((2 : ℝ)⁻¹ • (x + y)) ^ p +
      Packing.length D m w p ((2 : ℝ)⁻¹ • (x - y)) ^ p ≤
      (Packing.length D m w p x ^ p + Packing.length D m w p y ^ p) / 2 := by
  apply le_sub_iff_add_le.mp
  apply Packing.length_pow_le D m w p hp
  intro s hs
  apply le_sub_iff_add_le.mpr
  apply le_sub_iff_add_le'.mp
  apply Packing.length_pow_le D m w p hp
  intro t ht
  apply le_sub_iff_add_le'.mpr
  have plus : Packing.squares m w ((2 : ℝ)⁻¹ • (x + y)) =
      fun i => ((w i * x i + w i * y i) / 2) ^ 2 := by
    rw [hm]
    funext i
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
    ring
  have minus : Packing.squares m w ((2 : ℝ)⁻¹ • (x - y)) =
      fun i => ((w i * x i - w i * y i) / 2) ^ 2 := by
    rw [hm]
    funext i
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul]
    ring
  rw [plus, minus]
  refine energy_clarkson (fun _ _ h => hD h) hp (fun i => w i * x i)
    (fun i => w i * y i) ?_ hs ht
  intro u hu
  rw [← hm x, ← hm y]
  exact div_le_div_of_nonneg_right
    (add_le_add (Packing.energy_le D m w p hp x hu) (Packing.energy_le D m w p hp y hu))
    (by norm_num)

include hD in
/-- The real face norm satisfies the precise Clarkson law for the same
real exponent `p > 2` used to define its packing energy. -/
theorem realClarkson (x y : ι →₀ ℝ) :
    letI := realNorm D hsing w hw p hp
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
      (‖x‖ ^ p + ‖y‖ ^ p) / 2 :=
  lengthClarkson D hD w p hp (normAddGroupNorm ℝ) (Packing.real_squares w) x y

end IU179

#print axioms IU179.realClarkson
