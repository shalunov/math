import MartinLR.Recovery.GridCauchy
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

theorem scaled_sum_error (a : Inside f) (b : Inside g)
    (e : ∀ i, i < pow l → stretch (distance (recode (f i) q u) (g i)) p ≤ B) :
    stretch (distance (recode (accum f (pow l)) q u) (accum g (pow l))) p ≤ stretch B l := by
  unfold recode
  rw [stretch_dist,←sum_scale a,←sum_scale (scale_in a _),←sum_scale b]
  apply sum_error (scale_in (scale_in a _) _) (scale_in b _)
  intro i t
  rw [←stretch_dist]
  exact e i t

def value (H : N M → Real M → N M → Fn M) (d n k : N M) (x r h z : Real M) :=
  raw H d n (depth k) (cutIndex h z k) x r

def NearValue (H : N M → Real M → N M → Fn M)
    (x r h z : Real M) (d n p k : N M) :=
  ∀ j, k ≤ j →
    stretch (distance (recode (value H d n k x r h z) (depth k) (depth j))
      (value H d n j x r h z)) p ≤ stretch (pow (depth j)) (pos (strong H) d)

theorem value_cauchy (a : GridTables T row) (v : Along T row h z) (x r : Real M) (d n p : N M) :
    Later (NearValue (grid T row) x r h z d n p) := by
  let H := grid T row
  let l := pos (strong H) d
  let y := fun i => vd (strong H) d x (join r (point (fair l) i))
  let F := fun i => NearCell H (y i) h z n p
  have t : Binary F := fun i k => nearCellD a.terms
    (vdD (FnV.fixed (strong_clock a.terms).inside) (Num.const _) (RV.const _)
      ((RV.const _).join (pointD (fair l) i))) h z n p k
  have b : ∀ i, i < pow l → Later (F i) := fun i _ => cell_cauchy a (v d x _) n p
  apply (finite_later t (pow l) b).map
  intro k s j w
  exact scaled_sum_error (measured_in (fair l)
    (actualM a.terms d n (depth k) (cutIndex h z k) x r))
    (measured_in (fair l) (actualM a.terms d n (depth j) (cutIndex h z j) x r))
    (fun i h => s i h j w)

end MartinLR.Recovery.Hidden
