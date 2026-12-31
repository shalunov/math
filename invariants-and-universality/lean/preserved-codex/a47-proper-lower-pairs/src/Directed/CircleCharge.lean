import Directed.CircleAngle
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

theorem fee_upper (u : 0 < d) (a : Works d k a₁ a₂) (b : Works d k b₁ b₂) (W : N M) :
    d*d*W*fee d k a₁ a₂ b₁ b₂ ≤ 2*(k*k)*(chargeAt a₁ a₂ b₁ b₂ W + 1) := by
  have t := le_of_lt (charge_spec a₁ a₂ b₁ b₂ W a.1 b.1).2
  have p := mul_lle (2*(slope d k a₁ a₂*slope d k b₁ b₂)*(d*d*(d*d))) t
  have q := mul_lle (2*(chargeAt a₁ a₂ b₁ b₂ W + 1))
    (products (slope_lower u a) (slope_lower u b))
  unfold fee
  apply pad _ _ _ (add_bound p q)
  grind only

theorem fee_lower (u : 0 < d) (a : Works d k a₁ a₂) (b : Works d k b₁ b₂) (W : N M) :
    k*k*chargeAt a₁ a₂ b₁ b₂ W ≤ 2*(d*d)*W*fee d k a₁ a₂ b₁ b₂ := by
  have t := (charge_spec a₁ a₂ b₁ b₂ W a.1 b.1).1
  have p := mul_lle (4*(slope d k a₁ a₂*slope d k b₁ b₂)*(d*d*(d*d))) t
  have q := mul_rle (products (slope_upper u a) (slope_upper u b)) (chargeAt a₁ a₂ b₁ b₂ W)
  unfold fee
  apply pad _ _ _ (add_bound p q)
  grind only

variable {r₀ t₀ : Γ → N M}

theorem slopeD (u : Num A p) (v : Num A q) (a : Num A r₀) (b : Num A t₀) :
    Num A (fun z => slope (p z) (q z) (r₀ z) (t₀ z)) :=
  unitsD v ((timesD (timesD u u) (timesD b b)).add (timesD a a))

theorem leftD (u : Num A p) (v : Num A q) (a : Num A r₀) (b : Num A t₀) :
    Num A (fun z => left (p z) (q z) (r₀ z) (t₀ z)) :=
  timesD (slopeD u v a b) ((timesD (timesD u u) (timesD b b)).cut (timesD a a))

theorem rightD (u : Num A p) (v : Num A q) (a : Num A r₀) (b : Num A t₀) :
    Num A (fun z => right (p z) (q z) (r₀ z) (t₀ z)) :=
  timesD (slopeD u v a b) (timesD (timesD (Num.const _) u) (timesD a b))

end Tensor

end Directed
