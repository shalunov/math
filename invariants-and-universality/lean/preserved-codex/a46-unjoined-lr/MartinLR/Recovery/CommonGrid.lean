import MartinLR.Recovery.Recode
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (Measured Window point_eq point_id pointD)
open FirstJump.Coding.Internal (fair)
variable {φ : Real M → N M} {δ : N M}

open Consumer Chart
open FirstJump.Majorants.Internal (Converges quoteD limitD)
open FirstJump.Majorants.Internal.L2 (Band band_side approx approxW Graph grid)
variable {T : Real M → Fn M} {row : Fn M}

theorem recode_quote (v : Brackets f) (t : n ≤ q) (j : N M) :
    distance (recode (lo (f (cp j n))) n q) (lo (f (cp j q))) ≤ pow (IU823FO.cut q n) := by
  apply Energy.dist_bound
  · apply ll (recode_le t (v.coherent j n q))
    apply ll (v.narrow j q)
    rw [Cubical.as_succ]
    exact monoR _ (Sle.mpr (pow_pos _))
  apply ll (le_recode t (v.coherent j q n))
  unfold recode
  apply ll (stretch_mono _ (v.narrow j n))
  rw [Cubical.as_succ,stretch_add]
  exact refl _

theorem rate_pow (b : p ≤ n) (e : n ≤ q) :
    stretch (pow (IU823FO.cut q n)) p ≤ pow q := by
  apply ll (scale_order _ b)
  rw [scaled_pow]
  change recode (pow n) n q ≤ _
  rw [recode_pow e]
  exact refl _

theorem grid_pair (v : Brackets f) (b : Rounding.Cube f)
    (a : Band f i (S (S (S p))) l x) (z : S (S (S p)) ≤ n)
    (r : l ≤ n) (e : n ≤ q) :
    stretch (distance (recode (approx f i n n x) n q) (approx f i q q x)) p ≤ pow q := by
  have u : stretch (distance (approx f i n q x) (approx f i q q x)) (S p) ≤ pow q := by
    rw [stretch_dist]
    exact Energy.dist_bound (band_side v b a r (ll r e) q (ll z e))
      (band_side v b a (ll r e) r q (ll z e))
  have w : distance (recode (approx f i n n x) n q) (approx f i n q x) ≤
      pow (IU823FO.cut q n) := recode_quote v e _
  have m : S p ≤ n := ll (le_of_lt (next _)) (ll (le_of_lt (next _)) z)
  exact ll (stretch_mono _ (chain_error (refl _) w)) (half_add u (rate_pow m e))

end MartinLR.Recovery.Hidden
