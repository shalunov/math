import Directed.BinaryCode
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

theorem far_charge (p : 0 < a₂) (q : 0 < b₂)
    (v : a₂*b₂ ≤ t*diff (a₁*b₂) (b₁*a₂)) (ω : N M) :
    ω ≤ t*t*(chargeAt a₁ a₂ b₁ b₂ ω+1) := by
  have z := mul_pos p q
  apply dropR (mul_pos z z)
  have u := mul_rle (products v v) ω
  have w := mul_lle (t*t) (le_of_lt (charge_spec a₁ a₂ b₁ b₂ ω p q).2)
  apply pad _ _ _ (add_bound u w)
  grind only

theorem scale64 (x : N M) : x ≤ 64*(x+1) := by
  apply slack (63*x+64)
  grind only

theorem hard_score (p : 0 < a₂) (v : a₁ ≤ a₂)
    (t : 3*a₂ ≤ 4*a₁) (ω : N M) :
    chargeAt a₁ a₂ 1 1 ω ≤ 64*(score a₁ a₂ ω+1) := by
  unfold score target
  split
  · exact scale64 _
  apply ll (charge_cap p one_pos v (refl 1) ω)
  have z : a₂*2 ≤ 8*diff (a₁*2) (1*a₂) := by
    have r := mul_lle 8 (diff_bounds (a₁*2) (1*a₂)).1
    apply pad _ _ _ (add_bound r (add_bound (mul_lle 4 t) (zle (2*a₂))))
    grind only
  exact ll (far_charge p (PrefixGap.two_pos _) z ω) (.inl (by grind only))

theorem soft_score (p : 0 < a₂) (v : a₁ ≤ a₂)
    (t : 8*a₁ ≤ 7*a₂) (ω : N M) :
    chargeAt a₁ a₂ 1 2 ω ≤ 64*(score a₁ a₂ ω+1) := by
  unfold score target
  split
  · apply ll (charge_cap p (PrefixGap.two_pos _) v (le_of_lt (next 1)) ω)
    have z : a₂*1 ≤ 8*diff (a₁*1) (1*a₂) := by
      have r := mul_lle 8 (diff_bounds (a₁*1) (1*a₂)).2
      apply pad _ _ _ (add_bound r t)
      grind only
    exact ll (far_charge p one_pos z ω) (.inl (by grind only))
  exact scale64 _

theorem round_late (a : Proper P₁) (s : Together P₁ P₁) (n ω : N M) :
    ∃ l, ∀ j, l ≤ j → bill P₁ (code P₁) j j ω n ≤ 64*(losses P₁ j ω n+1) := by
  change ∃ l, ∀ j, l ≤ j → chargeAt (P₁.num j n) (P₁.den j n) 1 (divisor P₁ n) ω ≤ _
  unfold divisor
  split
  · obtain ⟨l,w⟩ := ‹hard P₁ n›
    exact ⟨l,fun j t => hard_score (a j n).1 (a j n).2 (w j t) ω⟩
  obtain ⟨l,w⟩ := soft_late a s ‹¬hard P₁ n›
  exact ⟨l,fun j t => soft_score (a j n).1 (a j n).2 (w j t) ω⟩

end Binary

end Directed
