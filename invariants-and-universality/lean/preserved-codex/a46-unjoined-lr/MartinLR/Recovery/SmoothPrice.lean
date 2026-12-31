import MartinLR.Recovery.MeanObstruction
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

variable {Q₁ : Γ → N M}

variable {B₁ B₂ : Real M → N M}
theorem measure_diff (a : Measured B₁) (b : Measured B₂)
    (v : Window l B₁) (u : Window l B₂)
    (e : stretch (lOne (list l) B₁ B₂) (plus p j) ≤ Listing.Lottery.times (pow q) (pow l)) :
    Thin (fun z => pow q < stretch (distance (B₁ z) (B₂ z)) p) j := by
  let f := fun i => distance (B₁ (point (list l) i)) (B₂ (point (list l) i))
  have r : Inside f := dist_in (measured_in (list l) a) (measured_in (list l) b)
  rw [power_left] at e
  apply (markov (n:=l) (d:=p) (k:=j) (B:=q) r e).sub
  intro z t
  have m := addr_agree (address_point (addr_lt l z))
  unfold Over f
  rwa [v _ _ m,u _ _ m]

theorem smooth_price (v : Brackets f) (b : Smooth f P) (h₀ : P h) (i p j : N M) :
    ∃ l, ∀ s, P s → Agree h s l → Later fun q =>
      Thin (fun z => pow q < stretch (distance (approx f i q q (insert h z))
        (approx f i q q (insert s z))) p) j := by
  obtain ⟨l,t⟩ := b i (plus p j)
  refine ⟨l,fun s y r => ⟨plus l (widthAt (plus p j)),fun q e => ?_⟩⟩
  let u := ll (leP ..) e
  exact measure_diff (approx_section v.inside _ _ _ h) (approx_section v.inside _ _ _ s)
    (approx_window f i q q h) (approx_window f i q q s)
    (t h s h₀ y r q q q u u (ll (leQ ..) e) (list (ev q)) (refl _) (refl _))

end MartinLR.Recovery.Hidden
