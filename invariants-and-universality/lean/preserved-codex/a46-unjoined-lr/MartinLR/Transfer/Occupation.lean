import MartinLR.Transfer.DynamicLayout
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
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

variable {I V' : Γ → N M}

def nodeID (i : N M) := lo (hi (config J i))

def layoutAt (i : N M) := (plan (nodeID J i) i).layout

def blocks (i : N M) := (plan (nodeID J i) i).trials
def width (i : N M) := (plan (nodeID J i) i).drawBits
def charge (i : N M) := blocks J i * width J i

def Occupation (f : Fn M) (z : N M) :=
  (layoutAt J (lo z)).Occupied (blocks J (lo z)) (f (lo z)) (hi z)

theorem nodePC : Computes C.o (nodeID J) := (configPC J).right.left
theorem node_id (v : AtCall J k c x t) : nodeID J (lo x)=c := by
  obtain ⟨j,r⟩ := v.1
  have a : entry J k j=visit c x t := r
  rw [nodeID,config_at J (asVisit J a),a,visit,hi_cp,lo_cp]

theorem sPC : Computes C.o (fun i => (plan (nodeID J i) i).s) :=
  ((ident.add (nodePC J).right.left).add (nodePC J).right.right.right.right).add (kon 10)

theorem logPC : Computes C.o (fun i => (plan (nodeID J i) i).logFan) :=
  ((mulPC (kon 24) (sPC J)).add (powerPC (mulPC (kon 36) (sPC J)))).add (kon 4)

theorem blocksPC : Computes C.o (blocks J) := powerPC (mulPC (kon 4) (sPC J))

theorem widthPC : Computes C.o (width J) :=
  ((mulPC (kon 8) (sPC J)).add (logPC J)).add
    (depthPC ident (nodePC J).right.left (nodePC J).right.right.right.right)

theorem chargePC : Computes C.o (charge J) := mulPC (blocksPC J) (widthPC J)

theorem layoutD (i : Num A I) : LayoutData.Def A (fun z => layoutAt J (I z)) :=
  let s := (FnV.fixed (sPC J).1).call i
  let g := (FnV.fixed (logPC J).1).call i
  ⟨powD (timesD (Num.const 14) s),powD g,timesD (powD (timesD (Num.const 8) s)) (powD g)⟩

theorem occupationD (h : Inside f) : LocalPred M (Occupation J f) :=
  fun z => (layoutD J z.lo).occupied ((FnV.fixed (blocksPC J).1).call z.lo)
    ((FnV.fixed h).call z.lo) z.hi

theorem drawn (h : ∀ i, Lottery.Box (blocks J i) (layoutAt J i).atoms (f i))
    (v : AtCall J k c x t) : Drawn (Occupation J f) c (lo x) (f (lo x)) := by
  unfold Drawn
  rw [←node_id J v]
  refine ⟨h _,fun j q => ?_⟩
  rwa [Occupation,lo_cp,hi_cp] at q

end Visits
end MartinLR.Transfer
