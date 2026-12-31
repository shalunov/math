import Directed.PriceGrowth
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

def approx (P Q : Track M) (n t j : N M) :=
  closeCounts (P.num j n) (P.den j n) (Q.num j n) (Q.den j n) t

theorem close_trans (_p : 0 < a₂) (q : 0 < b₂) (_s : 0 < x₂)
    (l : closeCounts a₁ a₂ b₁ b₂ (2*t)) (v : closeCounts b₁ b₂ x₁ x₂ (2*t)) :
    closeCounts a₁ a₂ x₁ x₂ t := by
  unfold closeCounts at *
  apply dropR (mul_pos (PrefixGap.two_pos _) q)
  have r := mul_lle (2*t) (diff_through a₁ a₂ b₁ b₂ x₁ x₂)
  apply pad _ _ _ (add_bound r (add_bound (mul_rle l x₂) (mul_rle v a₂)))
  grind only

theorem close_relax (l : closeCounts a₁ a₂ b₁ b₂ (2*t)) : closeCounts a₁ a₂ b₁ b₂ t := by
  unfold closeCounts at *
  apply pad _ _ _ (add_bound l (zle (t*diff (a₁*b₂) (b₁*a₂))))
  grind only

theorem force_jump (a : Proper P₁) (b : Proper P₂) (s : Together P₁ P₁) (u : Together P₂ P₂)
    (v : ¬∃ l, ∀ j, l ≤ j → approx P₁ P₂ n t j) :
    ∃ l, ∀ j, l ≤ j → pow (S n) ≤
      (2*(2*t))*(2*(2*t))*(bill P₁ P₂ j j (pow (S n)) n+1) := by
  obtain ⟨i,y⟩ := s n (2*t)
  obtain ⟨k,z⟩ := u n (2*(2*t))
  refine ⟨plus i k,fun j l => ?_⟩
  have g := not_forall.mp (show ¬∀ m, plus i k ≤ m → approx P₁ P₂ n t m from fun w => v ⟨_,w⟩)
  obtain ⟨m,c⟩ := g
  obtain ⟨r,w⟩ := not_imp.mp c
  apply far_charge (a j n).1 (b j n).1
  exact le_of_lt ((total _ _).resolve_left fun e =>
    w (close_trans (a m n).1 (a j n).1 (b m n).1 (y m j (ll (leP _ _) r) (ll (leP _ _) l))
      (close_trans (a j n).1 (b j n).1 (b m n).1 e (z j m (ll (leQ _ _) l) (ll (leQ _ _) r)))))

end Binary

end Directed
