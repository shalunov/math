import MartinLR.Recovery.ExcessConsumer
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

theorem stretch_cut (i j p : N M) :
    stretch (IU823FO.cut i j) p = IU823FO.cut (stretch i p) (stretch j p) := by
  rcases total i j with e|e
  · rw [(IU823FO.cut_le ..).mpr e,(IU823FO.cut_le ..).mpr (stretch_mono _ e),zero_stretch]
  obtain ⟨l,rfl⟩ := apart (le_of_lt e)
  rw [Exit.cut_plus,stretch_add,Exit.cut_plus]

theorem stretch_dist (i j p : N M) :
    stretch (distance i j) p = distance (stretch i p) (stretch j p) := by
  rw [distance,stretch_add,stretch_cut,stretch_cut]
  rfl

def recode (i n q : N M) := stretch i (IU823FO.cut q n)

theorem recode_id (i q : N M) : recode i q q = i := by
  rw [recode,(IU823FO.cut_le ..).mpr (refl q),stretch_zero]

theorem recode_le (t : n ≤ q) (v : stretch i q ≤ stretch j n) :
    recode i n q ≤ j := by
  apply cancel_stretch (n:=n)
  rwa [recode,stretch_swap,←stretch_assoc,Triangle.fill t]

theorem le_recode (t : n ≤ q) (v : stretch i n ≤ stretch j q) :
    i ≤ recode j n q := by
  apply cancel_stretch (n:=n)
  rwa [recode,stretch_swap,←stretch_assoc,Triangle.fill t]

theorem recode_pow (e : n ≤ q) : recode (pow n) n q = pow q := by
  rw [recode,pow,←stretch_assoc,Triangle.fill e]
  rfl

theorem recode_below (e : n ≤ q)
    (v : stretch i p ≤ stretch (pow n) j) :
    stretch (recode i n q) p ≤ stretch (pow q) j := by
  rw [recode,stretch_swap]
  apply ll (stretch_mono _ v)
  rw [stretch_swap]
  change stretch (recode (pow n) n q) j ≤ _
  rw [recode_pow e]
  exact refl _

theorem recode_above (e : n ≤ q)
    (v : stretch (recode i n q) p ≤ stretch (pow q) j) :
    stretch i p ≤ stretch (pow n) j := by
  apply cancel_stretch (n:=IU823FO.cut q n)
  rw [stretch_swap i,stretch_swap (pow n)]
  change stretch (recode i n q) p ≤ stretch (recode (pow n) n q) j
  rwa [recode_pow e]

end MartinLR.Recovery.Hidden
