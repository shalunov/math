import Directed.PriceNode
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

theorem bound_fork (h : Inside f) (p : Proper P₁)
    (s : S m ≤ n) (l : n ≤ span f j) (v W b : N M)
    (t : ∀ Y, Agree X Y m →
      boundAt (protectedCell f j i n b W P₁ v) f j i v n W b P₁ Y (S m)) :
    boundAt (protectedCell f j i n b W P₁ v) f j i v n W b P₁ X m := by
  let D := protectedCell f j i n b W P₁ v
  have d : Region M D := fun x => protectedD h _ _ _ _ _ _ (Num.const _) x
  have e := protectedL h l i b W P₁ v
  intro r
  by_cases g : ∃ Y, Agree X Y m ∧ D Y
  · obtain ⟨Y,a,u⟩ := g
    have w : 0 < overlap f j i v X m := by
      rw [overlap_move _ _ _ _ a]
      exact amount_pos (cellR h _ _ _) u.1 _ _
    have z : spent f j i v P₁ W X m ≤ b := by
      rw [spent_move h _ _ _ _ _ a]
      exact ll (running (step_in h _ _ _ _ _ _) (le_of_lt (Sle.mp s))) u.2
    have g₀ (Z) (a : Agree X Z m) := t Z a (by
      rw [spent_push h _ _ _ _ _ a]
      have y : overlap f j i v Z (S m) ≤ overlap f j i v X m := by
        rw [overlap_move _ _ _ _ a]
        exact overlap_mono h _ _ _ _ (le_of_lt (next m))
      have c := charge_cap w (p j m).1 y (p j m).2 W
      apply pad _ _ _ (add_bound z c)
      grind only)
    obtain ⟨U,h₀,a₀⟩ := Exit.bit_split X m 0 (.inl rfl)
    obtain ⟨V,h₁,a₁⟩ := Exit.bit_split X m 1 (.inr rfl)
    have o : overlap f j i v X m = overlap f j i v U (S m) + overlap f j i v V (S m) :=
      Reading.split (ll s l) h₀ h₁ a₀ a₁ (cellR h _ _ _) (cellL _ _ _ _)
    have q : amt D X m (span f j) = amt D U (S m) (span f j) + amt D V (S m) (span f j) :=
      Reading.split (ll s l) h₀ h₁ a₀ a₁ d e
    have y := depth_mono (j:=j) (i:=i) (v:=v) h d (fun _ u => u.1) X m
    have u₀ := g₀ U h₀
    have u₁ := g₀ V h₁
    rw [spent_push h _ _ _ _ _ h₀,budget_s,o] at u₀
    rw [spent_push h _ _ _ _ _ h₁,budget_s,o] at u₁
    rw [o] at w y ⊢
    rw [q] at y ⊢
    exact cost_fork w (p j m).1 _ _ y u₀ u₁
  have u : amt D X m (span f j) = 0 := Reading.zero (fun y a u => g ⟨y,a,u⟩)
  unfold costNode
  rw [u]
  apply pad _ _ _ (mul_lle (16*overlap f j i v X m) r)
  grind only

end Binary

end Directed
