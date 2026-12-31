import Directed.DualAccumulation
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

theorem pow_gap (h : i < j) : pow i < pow j := by
  apply tll _ (Radius.pow_mono (Sle.mpr h))
  change stretch 1 i < stretch 1 (S i)
  rw [stretch_s]
  simpa only [p0,pow] using strictR (pow i) (pow_pos i)

def playLength (k n : N M) := plus (S (S (S (S (S k))))) (S (S n))

theorem length_eq (k n : N M) :
    pow (playLength k n) = pow k*32*pow (S (S n)) := by
  unfold playLength
  rw [show ∀ i j : N M, pow (plus i j) = pow i * pow j by
    intro i j; unfold pow;rw [stretch_assoc,←power_right];rfl]
  rw [dbl_pow,dbl_pow,dbl_pow,dbl_pow,dbl_pow]
  grind only

theorem shares_le (h : Inside f) (i : N M) (l : j < pow k) :
    shares f i k j ≤ totalFee f k i := by
  have t := Binary.running (shares_in h i k) (Sle.mpr l)
  rw [sigmaS (shares_in h _ _)] at t
  exact ll (leQ _ _) t

theorem short_freq (h : Inside f) (c : ∀ i, cheap n k (shares f i k) (f i))
    (l : j < pow k) :
    stretch (freq f (pow (playLength k n)) (atom k j)) (S (S n)) < pow (playLength k n) := by
  let m := pow (playLength k n)
  let a := freq f m (atom k j)
  have t := growth_chain (total_in h k) (total_control h c) (pow k)
  rw [total_start h,←length_eq] at t
  have u : pow (pow k) * pow a ≤ pow (pow k*32) * pow k :=
    ll (mul_lle _ (shares_le h m l)) t
  have z : a < pow k*32 := by
    apply (split_lt _ _).resolve_right
    intro q
    have e := mul_rle (Radius.pow_mono q) (pow (pow k))
    rw [show pow a*pow (pow k) = pow (pow k)*pow a by grind only] at e
    exact nlt (ll e u) (mul_llt (pow_pos _) (pow_gap (depth_large k)))
  have w := mul_rlt z (pow_pos (S (S n)))
  rw [←length_eq] at w
  exact (show stretch a (S (S n)) = a*pow (S (S n)) from (power_right _ _).symm) ▸ w

end Game

end Observation

end Directed
