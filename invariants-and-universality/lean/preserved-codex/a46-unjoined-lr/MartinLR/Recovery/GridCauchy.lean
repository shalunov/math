import MartinLR.Recovery.CommonGrid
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

structure GridTables (T : Real M → Fn M) (row : Fn M) : Prop where
  names : Graph T
  terms : GridDef (grid T row)
  valid : ∀ y, Brackets (T y)
  cube : ∀ y, Rounding.Cube (T y)

def Along (T : Real M → Fn M) (row : Fn M) (h z : Real M) :=
  ∀ d x r, Converges (T (vd (strong (grid T row)) d x r)) (insert h z)

theorem grid_value (T : Real M → Fn M) (row : Fn M) (y z : Real M) (n q : N M) :
    grid T row n y q (address q z) = approx (T y) (row n) q q z :=
  approxW (T y) (row n) q q _ _ (addr_agree (address_point (addr_lt q z)))

theorem depth_le (e : i ≤ j) : depth i ≤ depth j :=
  sum_mono (sum_mono e e) (sum_mono e e)

theorem before_depth (i : N M) : i ≤ depth i := ll (leP ..) (leP ..)

def NearCell (H : N M → Real M → N M → Fn M) (y h z : Real M) (n p k : N M) :=
  ∀ j, k ≤ j →
    stretch (distance (recode (H n y (depth k) (cutIndex h z k)) (depth k) (depth j))
      (H n y (depth j) (cutIndex h z j))) p ≤ pow (depth j)

theorem nearCellD (a : GridDef H) (y : RV A Y) (h z : Real M) (n p : N M) (k : Num A I) :
    D A (fun v => NearCell H (Y v) h z n p (I v)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  let u := (a (Num.const n) y.up (depthD k.up)).call (cutIndexD h (RV.const z) k.up)
  let v := (a (Num.const n) y.up (depthD j)).call (cutIndexD h (RV.const z) j)
  exact (k.up.le j).imp ((stretchD
    (absD (stretchD u ((depthD j).cut (depthD k.up))) v) (Num.const _)).le (powerD (depthD j)))

theorem cell_cauchy (a : GridTables T row) (r : Converges (T y) (insert h z)) (n p : N M) :
    Later (NearCell (grid T row) y h z n p) := by
  obtain ⟨l,b⟩ := r (row n) (S (S (S p)))
  refine ⟨plus l (S (S (S p))),fun k e j v => ?_⟩
  unfold cutIndex
  rw [grid_value,grid_value]
  have w := ll e (before_depth _)
  exact grid_pair (a.valid _) (a.cube _) b (ll (leQ ..) w) (ll (leP ..) w) (depth_le v)

end MartinLR.Recovery.Hidden
