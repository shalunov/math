import Directed.RunningProduct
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

theorem variance_price (u : 0 < α) (v : α = x₁+x₂) (ω : N M) :
    2*(x₁*x₁+x₂*x₂)*ω ≤ α*α*(ω+4*(chargeAt x₁ α 1 2 ω+1)) := by
  have g := le_of_lt (charge_spec x₁ α 1 2 ω u (PrefixGap.two_pos _)).2
  have e : diff (x₁*2) (1*α) = diff x₁ x₂ := by
    apply diff_unique
    rcases diff_spec x₁ x₂ with h|h
    · exact .inl (by grind only)
    exact .inr (by grind only)
  rw [e] at g
  apply pad _ _ _ g
  rcases diff_spec x₁ x₂ with h|h <;> grind only

theorem both_sides (h : Inside f) (l : S m ≤ span f j) (i v : N M) (X : Real M) :
    overlap f j i v X m = side f j i v X m 0 + side f j i v X m 1 := by
  obtain ⟨Y,a,b⟩ := Exit.bit_split X m 0 (.inl rfl)
  obtain ⟨Z,u,o⟩ := Exit.bit_split X m 1 (.inr rfl)
  rw [side_branch _ _ _ _ a b,side_branch _ _ _ _ u o]
  exact Reading.split l a u b o (cellR h _ _ _) (cellL _ _ _ _)

theorem branch_price (h : Inside f) (l : S m ≤ span f j) (i ω : N M) (X : Real M) :
    factor true f j i (viewAt f j i X) X m*ω ≤
      factor false f j i (viewAt f j i X) X m*
        (ω+4*(chargeAt (wt f i X j (S m)) (wt f i X j m) 1 2 ω+1)) := by
  let v := viewAt f j i X
  have a : 0 < overlap f j i v X m :=
    amount_pos (cellR h _ _ _) (show cell f j i v X from rfl) _ _
  have z := both_sides h l i v X
  unfold wt
  rw [←overlap_move _ _ _ _ ((node_agree f j X).mono l),
    ←overlap_move _ _ _ _ ((node_agree f j X).mono (ll (le_of_lt (next _)) l))]
  change ev (plus (sqr (side f j i v X m 0)) (sqr (side f j i v X m 1)))*ω ≤
    sqr (overlap f j i v X m)*(ω+4*(chargeAt (overlap f j i v X (S m)) (overlap f j i v X m) 1 2 ω+1))
  unfold sqr ev
  simp only [plus_eq, mul_eq]
  have w : Agree X X m := fun _ _ => rfl
  rcases bit_cases X m with y|y
  · rw [←side_branch _ _ _ _ w y]
    apply pad _ _ _ (variance_price a z ω)
    grind only
  have q : overlap f j i v X m = side f j i v X m 1 + side f j i v X m 0 :=
    z.trans (comm _ _)
  rw [←side_branch _ _ _ _ w y]
  apply pad _ _ _ (variance_price a q ω)
  grind only

end Binary

end Directed
