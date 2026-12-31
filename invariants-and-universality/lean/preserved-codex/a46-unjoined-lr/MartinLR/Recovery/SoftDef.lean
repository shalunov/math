import MartinLR.Recovery.Soft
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

theorem varying_start {Z₀ : Γ → Real M} (a : GridDef H) (y : RV A Y) (h : RV A X)
    (n p : N M) (z : RV A Z₀) :
    D A (fun v => Later fun k => startCut H (Y v) (X v) n p k (Z₀ v)) := by
  apply D.exN
  apply D.allN
  let k := Num.norm (V.last A.up)
  let q := depthD k
  let i := addressD q (insertD h.up.up z.up.up)
  exact ((Num.norm (V.last A)).up.le k).imp ((powerD q).lt
    (stretchD ((a (Num.const n) y.up.up q).call i) (Num.const p)))

theorem softD (a : GridDef H) (y : RV A Y) (h U : Real M)
    (b n p : N M) (j : Num A I) (l : Num A J) :
    D A (fun v => Soft H (Y v) h U b n p (I v) (J v)) := by
  apply allR
  let s := RV.view (V.last A)
  apply D.imp (openD (RV.const U) (Num.const b) s).neg
  apply D.imp (agreeD (RV.const h) s l.up)
  apply D.exR
  let B := RV.view (V.last A.up)
  apply D.and (boundD B j.up.up)
  apply allR
  let z := RV.view (V.last A.up.up)
  exact (varying_start a y.up.up.up s.up.up n p z).imp (openD B.up j.up.up.up z)

end MartinLR.Recovery.Hidden
