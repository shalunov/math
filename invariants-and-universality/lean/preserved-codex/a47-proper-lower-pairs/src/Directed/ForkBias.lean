import Directed.ProfileTransport
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}

theorem ratio_bill (q : 0 < γ) (v : 0 < δ)
    (t : s₁*(diff (a₂*δ) (b₂*γ)*diff (a₂*δ) (b₂*γ))*(γ*γ) ≤
         s₂*(diff (x₁*γ) (x₂*γ)*diff (x₁*γ) (x₂*γ))*(δ*δ))
    (ω : N M) :
    s₁*chargeAt a₂ γ b₂ δ ω ≤ s₂*(chargeAt x₁ γ x₂ γ ω+1) := by
  have a := (charge_spec a₂ γ b₂ δ ω q v).1
  have b := le_of_lt (charge_spec x₁ γ x₂ γ ω q q).2
  apply dropR (mul_pos (mul_pos (mul_pos q v) (mul_pos q v)) (mul_pos q q))
  have z := add_bound (mul_lle (s₁*(γ*γ)) a) (add_bound (mul_rle t ω)
    (mul_lle (s₂*(δ*δ)) b))
  apply pad _ _ _ z
  grind only

theorem toward_unit (a : 0 < x₁+x₂) (h : 3*x₂ ≤ x₁) (ω : N M) :
    (x₁+x₂)*chargeAt x₁ (x₁+x₂) 1 1 ω ≤
      x₂*(chargeAt x₁ (x₁+x₂) x₂ (x₁+x₂) ω+1) := by
  apply ratio_bill a one_pos
  obtain ⟨g,r⟩ := apart h
  rw [plus_eq] at r
  have t : diff (x₁*1) (1*(x₁+x₂)) = x₂ := diff_unique (.inr (by grind only))
  have b : diff (x₁*(x₁+x₂)) (x₂*(x₁+x₂)) = (2*x₂+g)*(x₁+x₂) :=
    diff_unique (.inl (by grind only))
  rw [t,b]
  apply slack (x₂*(3*x₂*g+g*g)*((x₁+x₂)*(x₁+x₂)))
  grind only

theorem toward_half (a : 0 < x₁+x₂) (h : x₁ ≤ 3*x₂) (ω : N M) :
    (x₁+x₂)*chargeAt x₁ (x₁+x₂) 1 2 ω ≤
      x₂*(chargeAt x₁ (x₁+x₂) x₂ (x₁+x₂) ω+1) := by
  apply ratio_bill a (PrefixGap.two_pos _)
  have t : diff (x₁*2) (1*(x₁+x₂)) = diff x₁ x₂ := by
    apply diff_unique
    rcases diff_spec x₁ x₂ with e|e
    · exact .inl (by grind only)
    exact .inr (by grind only)
  have b : diff (x₁*(x₁+x₂)) (x₂*(x₁+x₂)) = diff x₁ x₂*(x₁+x₂) := by
    apply diff_unique
    rcases diff_spec x₁ x₂ with e|e
    · exact .inl (by grind only)
    exact .inr (by grind only)
  rw [t,b]
  apply pad _ _ _ (mul_rle h (diff x₁ x₂*diff x₁ x₂*((x₁+x₂)*(x₁+x₂))))
  grind only

end Binary

end Directed
