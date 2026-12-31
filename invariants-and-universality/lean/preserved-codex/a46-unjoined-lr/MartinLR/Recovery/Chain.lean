import MartinLR.Recovery.StageStep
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

theorem chain_error {α β γ : N M} (a : distance β α ≤ d) (b : distance γ β ≤ e) :
    distance γ α ≤ plus d e := by
  apply Energy.dist_bound
  · have u := ll (to_distance _ _) (monoR _ a)
    have v := ll (to_distance _ _) (monoR _ b)
    rw [← add_assoc]
    exact ll v (monoL _ u)
  rw [comm d e,← add_assoc]
  rw [distance_symm] at a b
  exact ll (ll (to_distance _ _) (monoR _ a))
    (monoL _ (ll (to_distance _ _) (monoR _ b)))

theorem sum_chain (h : Inside f) (t : Inside g)
    (e : ∀ i, i < k → distance (f (S i)) (f i) ≤ g i) :
    distance (f k) (f 0) ≤ accum g k := by
  suffices u : ∀ n, n ≤ k → distance (f n) (f 0) ≤ accum g n from u k (refl k)
  apply D.ind (r:=fun n => n ≤ k → distance (f n) (f 0) ≤ accum g n)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp
      ((absD ((FnV.fixed h).call i) (Num.const _)).le (accumD t i))
  · intro _
    rw [accum_zero t]
    exact Energy.dist_bound (by rw [p0];exact refl _) (by rw [p0];exact refl _)
  intro i b q
  rw [accum_s t]
  exact chain_error (b (ll (le_of_lt (next _)) q)) (e _ (Sle.mp q))

end MartinLR.Recovery.Hidden
