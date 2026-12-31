import Directed.LabelEnergy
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

theorem products (a : α ≤ β) (b : γ ≤ δ) : α*γ ≤ β*δ :=
  ll (mul_rle a γ) (mul_lle β b)

theorem undo_sqr (a : α*α ≤ β*β) : α ≤ β := by
  apply (total _ _).resolve_right
  intro y
  exact nlt a (llt (mul_rle (le_of_lt y) β) (mul_llt (llt (zle _) y) y))

theorem square_gap (a : ρ ≤ ξ) (b : ξ ≤ κ) :
    ξ*ξ + 2*κ*ρ ≤ ρ*ρ + 2*κ*ξ := by
  obtain ⟨r,rfl⟩ := apart a
  obtain ⟨t,rfl⟩ := apart b
  rw [plus_eq,plus_eq]
  exact slack (r*r + 2*t*r) (by grind)

theorem affinity_gap (a : ρ*ρ + δ ≤ ξ*ξ) (b : ξ ≤ κ)
    (h : α + ξ ≤ κ + ρ) :
    2*κ*α + δ ≤ 2*κ*κ := by
  have u := undo_sqr (ll (leP _ _) a)
  have w := square_gap u b
  have q := mul_lle (2*κ) h
  rw [show 2*κ*(α + ξ) = 2*κ*α + 2*κ*ξ by grind,
      show 2*κ*(κ + ρ) = 2*κ*κ + 2*κ*ρ by grind] at q
  grind only

/-- The cross term at a fork is bounded by the arithmetic mean of
the two cross masses. Their difference leaves the squared determinant. -/
theorem cross_term (a : x₁*x₁*α ≤ a₁*b₁*β) (b : x₂*x₂*α ≤ a₂*b₂*β)
    (h : a₁*b₂ = a₂*b₁ + γ ∨ a₂*b₁ = a₁*b₂ + γ) :
    (2*x₁*x₂*α)*(2*x₁*x₂*α) + γ*γ*(β*β) ≤
      ((a₁*b₂ + a₂*b₁)*β)*((a₁*b₂ + a₂*b₁)*β) := by
  have v := mul_lle 4 (products a b)
  apply ll _ (ll (monoL (γ*γ*(β*β)) v) _)
  · rw [plus_eq];exact Or.inl (by grind)
  rw [plus_eq]
  apply Or.inl
  rcases h with p|p <;> grind

end Predictor

end Directed
