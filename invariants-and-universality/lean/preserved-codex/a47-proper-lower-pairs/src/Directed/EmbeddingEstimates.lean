import Directed.TrackEmbed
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix interchange singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

theorem embed_close (u : 0 < d) (v : Good d k P₁ j n) (t : Good d k P₂ j n)
    (a : totalBill P₁ P₂ j j n ≤ r*pow n) (p : n ≤ pow n) (q : 0 < pow n) :
    d*d*gap (pow n) (embed d k P₁ j n) (embed d k P₂ j n) ≤ 4*mag k n*(r+1) := by
  have s := (embed_cos u v t).1.2
  have z := gap_eq (pow n) (embed d k P₁ j n) (embed d k P₂ j n)
  rw [embed_self u v,embed_self u t] at z
  have b := mul_lle (2*mag k n) (add_bound a p)
  apply dropL q
  apply pad _ _ _ (mul_lle 2 (add_bound s b))
  grind only

theorem embed_far (u : 0 < d) (v : Good d k P₁ j n) (t : Good d k P₂ j n)
    (a : 4*r*(d*d)*pow n ≤ totalBill P₁ P₂ j j n) (q : 0 < pow n) :
    2*r*pair (pow n) (embed d k P₁ j n) (embed d k P₂ j n) ≤ mag k n := by
  let e := pair (pow n) (embed d k P₁ j n) (embed d k P₂ j n)
  have s := (embed_cos u v t).2
  unfold Match at s
  have z := mul_lle e a
  have u₀ := zle (2*(d*d*pow n)*e)
  apply dropL (mul_pos (two_pos M) (mul_pos (mul_pos u u) q))
  apply pad _ _ _ (add_bound s (add_bound z u₀))
  unfold e
  grind only

theorem pow_index (n : N M) : n ≤ pow n := by
  apply D.ind (r:=fun k => k ≤ pow k) _ _ _ n
  · let i := Num.norm (V.root M)
    exact i.le (stretchD (Num.const 1) i)
  · exact zle _
  intro i h
  rw [Energy.pow_next,PrefixGap.succ_add]
  exact add_bound (Sle.mpr (pow_pos _)) h

theorem mag_pos (u : 0 < k) (n : N M) : 0 < mag k n := by
  apply D.ind (r:=fun j => 0 < Lottery.volume (k*k) j) _ _ _ n
  · exact (Num.const _).lt (volumeD (Num.const _) (Num.norm (V.root M)))
  · rw [vol0]
    exact one_pos
  intro j h
  rw [volS]
  exact mul_pos (mul_pos u u) h

end Tensor

end Directed
