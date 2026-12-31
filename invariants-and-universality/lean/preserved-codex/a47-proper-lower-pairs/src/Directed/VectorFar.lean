import Directed.VectorClose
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
set_option maxHeartbeats 770000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}


def empty (n : N M) := IU823FO.tab n (fun _ => 0)

theorem empty_pair (n y : N M) : pair n (empty n) y = 0 := by
  have e (i) (h : i < n) : atRow (empty n) i = 0 := look_tab (inside_const _) h
  refine (sigma_eq (fnProd (row_in _) (row_in _)) (inside_const 0) ?_).trans (times_zero _)
  intro i t
  rw [e i t]
  exact times0 _

theorem probe (n x y z : N M) (u : pair n z z ≤ pair n z x)
    (v : 2*pair n z y ≤ pair n z z) : pair n z z ≤ 4*gap n x y := by
  have q := four n z (empty n) x y 2
  have t := gap_eq n z (empty n)
  rw [empty_pair,empty_pair] at q
  rw [pair_sym,empty_pair,empty_pair] at t
  apply pad _ _ _ (add_bound q (add_bound (mul_lle 4 u) (mul_lle 2 v)))
  grind only

theorem agg_far (u : Inside a) (v : Inside b) (p : 0 < k)
    (l : i < k) (h : ∀ j, j < k → 2*k*pair n (a i) (b j) ≤ pair n (a i) (a i)) :
    pair n (a i) (a i) ≤ 4*gap n (basket k n a) (basket k n b) := by
  apply probe
  · rw [pair_sum u]
    exact sum_at (pair_in (inside_const _) u n) l
  rw [pair_sum v]
  apply dropL p
  have t := pair_in (inside_const (a i)) v n
  have z := sum_cap (fnProd (inside_const (2*k)) t) h
  rw [sum_lmul _ t] at z
  apply pad _ _ _ z
  grind only

theorem agg_cap (u : Inside a) (v : Inside b) (p : 0 < k)
    (l : ∀ i, i < k → pair n (a i) (a i) = δ)
    (h : ∀ i, i < k → pair n (b i) (b i) = δ) :
    gap n (basket k n a) (basket k n b) ≤ k*k*(2*δ) := by
  have q (i) (t : i < k) : 1*gap n (a i) (b i) ≤ 2*δ := by
    have β := gap_eq n (a i) (b i)
    rw [l i t,h i t] at β
    exact slack (2*pair n (a i) (b i)) (by grind only)
  have w := agg_close u v p q
  apply pad _ _ _ w
  grind only

end Tensor

end Directed
