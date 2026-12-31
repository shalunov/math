import Directed.ForkBias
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

def target (u v ω : N M) :=
  if chargeAt u v 1 1 ω ≤ chargeAt u v 1 2 ω then (1 : N M) else 2

def score (u v ω : N M) := chargeAt u v 1 (target u v ω) ω

theorem target_pos (u v ω : N M) : 0 < target u v ω := by
  unfold target
  split
  · exact one_pos
  exact PrefixGap.two_pos _

theorem score_le (u v ω : N M) : score u v ω ≤ chargeAt u v 1 1 ω ∧
    score u v ω ≤ chargeAt u v 1 2 ω := by
  unfold score target
  split
  · exact ⟨refl _,‹_›⟩
  exact ⟨le_of_lt ((total _ _).resolve_left ‹_›),refl _⟩

theorem fork_aux (a : 0 < x₁+x₂) (v : 0 < γ) (u : x₂ ≤ x₁) (b ω : N M)
    (q : 0 < δ) (e : score b γ ω ≤ chargeAt b γ 1 δ ω)
    (t : (x₁+x₂)*chargeAt x₁ (x₁+x₂) 1 δ ω ≤
      x₂*(chargeAt x₁ (x₁+x₂) x₂ (x₁+x₂) ω+1)) :
    (x₁+x₂)*score b γ ω ≤ 16*(x₁*(chargeAt x₁ (x₁+x₂) b γ ω+2) +
      x₂*(chargeAt x₂ (x₁+x₂) b γ ω+2)) := by
  have c := charge_triangle b γ x₁ (x₁+x₂) 1 δ ω v a q
  have d := charge_triangle x₁ (x₁+x₂) b γ x₂ (x₁+x₂) ω a v a
  rw [charge_symm b γ x₁] at c
  rw [charge_symm b γ x₂] at d
  have p := mul_lle (x₁+x₂) (ll e c)
  have y := mul_rle u (6*chargeAt x₁ (x₁+x₂) b γ ω)
  have s := add_bound p (add_bound (mul_lle 2 t) (add_bound (mul_lle (2*x₂) d) y))
  have z := zle (8*x₁*chargeAt x₁ (x₁+x₂) b γ ω + 12*x₂*chargeAt x₂ (x₁+x₂) b γ ω +
    28*x₁+18*x₂)
  apply pad _ _ _ (add_bound s z)
  grind only

theorem fork_direct (a : 0 < x₁+x₂) (v : 0 < γ) (u : x₂ ≤ x₁) (b ω : N M) :
    (x₁+x₂)*score b γ ω ≤ 16*(x₁*(chargeAt x₁ (x₁+x₂) b γ ω+2) +
      x₂*(chargeAt x₂ (x₁+x₂) b γ ω+2)) := by
  rcases total x₁ (3*x₂) with h|h
  · exact fork_aux a v u b ω (PrefixGap.two_pos _) (score_le _ _ _).2 (toward_half a h ω)
  exact fork_aux a v u b ω one_pos (score_le _ _ _).1 (toward_unit a (le_of_lt h) ω)

theorem fork_estimate (a : 0 < x₁+x₂) (v : 0 < γ) (b ω : N M) :
    (x₁+x₂)*score b γ ω ≤ 16*(x₁*(chargeAt x₁ (x₁+x₂) b γ ω+2) +
      x₂*(chargeAt x₂ (x₁+x₂) b γ ω+2)) := by
  rcases total x₂ x₁ with h|h
  · exact fork_direct a v h _ _
  have t := fork_direct (x₁:=x₂) (x₂:=x₁) (by rw [←plus_eq,comm];exact a) v (le_of_lt h) b ω
  rw [show x₂+x₁ = x₁+x₂ from comm _ _] at t
  apply pad _ _ _ t
  grind only

end Binary

end Directed
