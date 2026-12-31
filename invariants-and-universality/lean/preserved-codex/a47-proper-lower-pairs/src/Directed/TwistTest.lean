import Directed.TwistCounts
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
open PrefixGap
variable {g : Fn M}

theorem high_ratio (l : closeCounts a₁ a₂ 1 1 16) : 15*a₂ ≤ 16*a₁ := by
  unfold closeCounts at l
  apply pad _ _ _ (add_bound l (mul_lle 16 (diff_bounds (a₁*1) (1*a₂)).2))
  grind only

theorem low_ratio (l : closeCounts a₁ a₂ 1 2 16) : 16*a₁ ≤ 9*a₂ := by
  unfold closeCounts at l
  apply dropL (two_pos M)
  apply pad _ _ _ (add_bound l (mul_lle 16 (diff_bounds (a₁*2) (1*a₂)).1))
  grind only

theorem gate_test (a : 0 < α) (p : closeCounts β α 1 1 16) (q : closeCounts γ β 1 2 16)
    (s : α = 2*δ) (w : closeCounts ε δ 1 (divisor P₁ n) 16)
    (t : ¬gate r X n → β = 2*ε) (u : gate r X n → β+2*ε ≤ α+γ) :
    gate r X n ↔ ¬hard P₁ n := by
  have z := high_ratio p
  have y := low_ratio q
  constructor
  · intro v h
    rw [divisor,ite_eq_left h] at w
    have c := high_ratio w
    have d : 89*α ≤ 0 := by
      have g := add_bound (mul_lle 7 z) (mul_lle 16 (add_bound (mul_lle 2 c)
        (add_bound y (mul_lle 16 (u v)))))
      rw [s] at g ⊢
      apply pad _ _ _ g
      grind only
    exact nlt d (mul_pos (ltS.mpr (zle _)) a)
  intro v
  rw [divisor,ite_eq_right v] at w
  apply Classical.byContradiction
  intro h
  have d : 6*α ≤ 0 := by
    have g := add_bound z (mul_lle 2 (low_ratio w))
    rw [s,t h] at g
    rw [s]
    apply pad _ _ _ g
    grind only
  exact nlt d (mul_pos (ltS.mpr (zle _)) a)

theorem wt_plain (l : n ≤ j) (f : Fn M) (i : N M) (X : Real M) :
    wt f i X j n = overlap f j i (viewAt f j i X) X n := by
  unfold wt
  rw [overlap_move _ _ _ _ ((node_agree f j X).mono (ll l (leP _ _)))]

theorem twist_wt (h : Inside f) (l : i < k) (X : Real M) (r : N M) (v : n ≤ j) :
    wt (turn f r k) i X j n =
      amt (fun x => Predictor.cell f j i (viewAt f j i (twist r X)) (twist r x)) X n (S (span f j)) := by
  have q : Predictor.cell (turn f r k) j i (viewAt (turn f r k) j i X) =
      fun x => Predictor.cell f j i (viewAt f j i (twist r X)) (twist r x) := by
    funext x
    unfold Predictor.cell
    rw [turn_view h l,turn_view h l]
  rw [wt_plain v,overlap,q,turn_span]

end Binary

end Directed
