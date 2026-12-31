import Directed.PriceCap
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

theorem spent_value (h : Inside f) (l : n ≤ j) (i : N M) (X : Real M) (P : Track M) :
    spent f j i (viewAt f j i X) P (pow n) X n =
      totalBill (trial h i X) P j j n + n*2 := by
  let u := bill_in (trial h i X) P j j (pow n)
  have z := inside_const (M:=M) 2
  unfold spent totalBill
  rw [←plus_eq,←mul_eq,show times n 2 = sigma n (fun _ => 2) from rfl,←sigma_add u z]
  apply sigma_eq (step_in h _ _ _ _ _ _) (inside_add u z)
  intro m a
  unfold stepCost
  have b := ll (Sle.mpr a) (ll l (leP j (lo (f j))))
  rw [overlap_move _ _ _ _ ((node_agree f j X).mono b),
    overlap_move _ _ _ _ ((node_agree f j X).mono (ll (le_of_lt (next m)) b))]
  rfl

def Trim (P : Track M) := ∃ b, ∀ n L, ∃ j, L ≤ j ∧ budget P j (pow n) n ≤ b * pow n

theorem trial_price (h : Inside f) (l : n ≤ j) (i t b e : N M) (Y : Real M)
    (w : 16*(b+2+3)*pow e*pow n ≤ budget (trial h t Y) j (pow n) n) :
    Thin (fun x => debit h i t j n x Y ≤ b*pow n) e := by
  apply (cell_price h (trial_proper h t Y) (ll l (leP _ _)) (pow_pos n) i (b+2) e w).sub
  intro X z
  refine ⟨viewAt f j i X,rfl,?_⟩
  rw [spent_value h l]
  unfold debit at z
  apply pad _ _ _ (add_bound z (mul_rle (pow_index n) 2))
  grind only

end Binary

end Directed
