import Directed.FourTerms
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


theorem agg_step (u : Inside a) (v : Inside b) (h : ∀ i, i < k → δ*gap n (a i) (b i) ≤ ε)
    (x y : N M) :
    δ*(2*k)*(pair n x (basket k n a)+pair n y (basket k n b)) ≤
      δ*(2*k)*(pair n x (basket k n b)+pair n y (basket k n a))+
      k*(δ*gap n x y + k*k*ε) := by
  have p (x) {f : Fn M} (s : Inside f) := pair_in (inside_const x) s n
  have q (x y) {f g : Fn M} (u : Inside f) (v : Inside g) :=
    fnProd (inside_const (δ*(2*k))) (fnPlus (p x u) (p y v))
  have r := inside_const (δ*gap n x y+k*k*ε)
  have z (i) (l : i < k) :
      δ*(2*k)*(pair n x (a i)+pair n y (b i)) ≤
        δ*(2*k)*(pair n x (b i)+pair n y (a i))+(δ*gap n x y+k*k*ε) := by
    apply pad _ _ _ (add_bound (mul_lle δ (four n x y (a i) (b i) k))
      (mul_lle (k*k) (h i l)))
    grind only
  have t := sigma_mono (q x y u v) (fnPlus (q x y v u) r) z
  rw [sum_add (q x y v u) r,sum_lmul _ (fnPlus (p x u) (p y v)),
    sum_lmul _ (fnPlus (p x v) (p y u)),sum_add (p x u) (p y v),
    sum_add (p x v) (p y u),sum_const] at t
  simp only [pair_sum u,pair_sum v]
  exact t

theorem agg_close (u : Inside a) (v : Inside b) (q : 0 < k)
    (h : ∀ i, i < k → δ*gap n (a i) (b i) ≤ ε) :
    δ*gap n (basket k n a) (basket k n b) ≤ k*k*ε := by
  have t := agg_step u v h (basket k n a) (basket k n b)
  rw [pair_sym n (basket k n b) (basket k n a)] at t
  have := gap_eq n (basket k n a) (basket k n b)
  apply dropL q
  apply pad _ _ _ t
  grind only

theorem matched_close {π : Fn M} (u : Inside a) (v : Inside b) (q : 0 < k)
    (w : Inside π) (l : ∀ i, i < k → π i < k)
    (h : ∀ i j, i < k → j < k → π i = π j → i = j)
    (s : ∀ j, j < k → ∃ i, i < k ∧ π i = j)
    (p : ∀ i, i < k → δ*gap n (a i) (b (π i)) ≤ ε) :
    δ*gap n (basket k n a) (basket k n b) ≤ k*k*ε := by
  rw [←basket_perm w v n l h s]
  exact agg_close u (fnComp v w) q p

end Tensor

end Directed
