import Directed.Affinity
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800

theorem binary_gap (a : x₁*x₁*α ≤ a₁*b₁*β) (b : x₂*x₂*α ≤ a₂*b₂*β)
    (h : a₁*b₂ = a₂*b₁ + γ ∨ a₂*b₁ = a₁*b₂ + γ) :
    let K := (a₁+a₂)*(b₁+b₂)*β
    2*K*((x₁+x₂)*(x₁+x₂)*α) + γ*γ*(β*β) ≤ 2*K*K := by
  apply affinity_gap (cross_term a b h)
  · exact slack ((a₁*b₁ + a₂*b₂)*β) (by grind)
  have v := monoR (2*x₁*x₂*α + (a₁*b₂+a₂*b₁)*β) (sum_mono a b)
  simp only [plus_eq] at v
  exact ll (Or.inl (by grind)) (ll v (Or.inl (by grind)))

theorem scaled_gap (u : 0 < ω) (p : 0 < κ) (a : 2*ω ≤ β)
    (q : δ*(κ*κ) ≤ γ*γ*ω)
    (g : 2*(κ*β)*α + γ*γ*(β*β) ≤ 2*(κ*β)*(κ*β)) :
    α + κ*δ ≤ κ*β := by
  have n := mul_rle g ω
  have m := mul_rle q (β*β)
  have e := mul_lle (δ*(κ*κ)*β) a
  have y : 0 < 2*ω := tll u (slack ω (by grind))
  have z : 0 < β := tll y a
  apply dropL (mul_pos y (mul_pos p z))
  rw [show 2*ω*(κ*β)*(α+κ*δ) = 2*(κ*β)*α*ω + δ*(κ*κ)*β*(2*ω) by grind,
    show 2*ω*(κ*β)*(κ*β) = 2*(κ*β)*(κ*β)*ω by grind]
  apply ll _ n
  rw [show (2*(κ*β)*α + γ*γ*(β*β))*ω = 2*(κ*β)*α*ω + γ*γ*ω*(β*β) by grind]
  exact sum_mono (refl _) (ll e (ll (Or.inl (by grind)) m))

theorem comparison_fork (u : 0 < ω) (p : 0 < (a₁+a₂)*(b₁+b₂))
    (w : 2*ω ≤ β) (q : δ*(((a₁+a₂)*(b₁+b₂))*((a₁+a₂)*(b₁+b₂))) ≤ γ*γ*ω)
    (h : a₁*b₂ = a₂*b₁ + γ ∨ a₂*b₁ = a₁*b₂ + γ)
    (a : x₁*x₁*α ≤ a₁*b₁*(β+δ)) (b : x₂*x₂*α ≤ a₂*b₂*(β+δ)) :
    (x₁+x₂)*(x₁+x₂)*α ≤ (a₁+a₂)*(b₁+b₂)*β := by
  have s := scaled_gap u p (ll w (leP β δ)) q (binary_gap a b h)
  rw [plus_eq,show (a₁+a₂)*(b₁+b₂)*(β+δ) = (a₁+a₂)*(b₁+b₂)*β + (a₁+a₂)*(b₁+b₂)*δ by grind] at s
  grind only

end Predictor

end Directed
