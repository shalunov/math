import MartinLR.Transfer.Occupation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Allocation

def scale (i : N M) := (plan (nodeID J i) i).s

def scaleBits (s : N M) := 36*s
def offsetBits (s : N M) := S (24*s + S (Schedule.steps s))
def rankBits (s : N M) := 2*s
def pairBits (s : N M) := scaleBits s+offsetBits s
def stride (s : N M) := pairBits s + Schedule.lanes s * rankBits s
def reserve (i : N M) := charge J i + blocks J i*stride (scale J i)

theorem span_pow (s : N M) : Schedule.span s=pow (offsetBits s) := by
  rw [offsetBits,Grid.twoS,Grid.powPlus,Schedule.span,Schedule.lanes]
  grind

theorem offsetPC (g : Computes o f) :
    Computes o (fun z => offsetBits (f z)) :=
  ((mulPC (kon 24) g).add (powerPC (mulPC (kon 36) g)).succ).succ

theorem stridePC (g : Computes o f) : Computes o (fun z => stride (f z)) :=
  ((mulPC (kon 36) g).add (offsetPC g)).add
    (mulPC (powerPC (mulPC (kon 24) g)) (mulPC (kon 2) g))

theorem reservePC : Computes C.o (reserve J) :=
  (chargePC J).add (mulPC (blocksPC J) (stridePC (sPC J)))

end Allocation
end Visits
end MartinLR.Transfer
