import Directed.CirclePoint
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

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}

theorem cosine_law (u : 0 < d) (a : a₁ ≤ a₂) (b : b₁ ≤ b₂) :
    cosine d a₁ a₂*cosine d b₁ b₂+sine d a₁ a₂*sine d b₁ b₂ +
      2*(d*d)*(diff (a₁*b₂) (b₁*a₂)*diff (a₁*b₂) (b₁*a₂)) =
      radius d a₁ a₂*radius d b₁ b₂ := by
  have p := cosine_eq u a
  have q := cosine_eq u b
  unfold radius sine
  rcases diff_spec (a₁*b₂) (b₁*a₂) with e|e <;> grind only

theorem kernel_fee (u : 0 < d) (a : Works d k a₁ a₂) (b : Works d k b₁ b₂) :
    kernel d k a₁ a₂ b₁ b₂ + fee d k a₁ a₂ b₁ b₂ = k*k := by
  have t := cosine_law u a.2.1 b.2.1
  have p := unit_eq u a
  have q := unit_eq u b
  unfold kernel left right fee
  grind only

theorem kernel_self (u : 0 < d) (a : Works d k a₁ a₂) : kernel d k a₁ a₂ a₁ a₂ = k*k := by
  have h := kernel_fee u a a
  have z : diff (a₁*a₂) (a₁*a₂) = 0 := diff_unique (.inl (by grind only))
  unfold fee at h
  rw [z] at h
  grind only

theorem fee_bound (u : 0 < d) (a : Works d k a₁ a₂) (b : Works d k b₁ b₂) :
    fee d k a₁ a₂ b₁ b₂ ≤ k*k :=
  ll (leQ _ _) (.inl (kernel_fee u a b))

theorem slope_lower (u : 0 < d) (a : Works d k a₁ a₂) :
    slope d k a₁ a₂*(d*d*(a₂*a₂)) ≤ k :=
  ll (mul_lle _ (radius_lower _ _ _)) (.inl (unit_eq u a))

theorem slope_upper (u : 0 < d) (a : Works d k a₁ a₂) :
    k ≤ slope d k a₁ a₂*(2*(d*d*(a₂*a₂))) :=
  ll (.inl (unit_eq u a).symm) (mul_lle _ (radius_upper u a.2.1))

end Tensor

end Directed
