import MartinLR.Transfer.VisitRead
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

variable {d p q h n : Fn M}
theorem beforePC (da : Computes o d) (aa : Computes o a) (pa : Computes o p) (ba : Computes o b) :
    Check o (fun i => Schedule.Before (d i) (a i) (p i) (b i)) := by
  apply (Check.le (mulPC aa (powerPC pa)) (mulPC ba (powerPC da))).congr
  intro i
  rw [Schedule.Before,CDF.Steps.scale,CDF.Steps.scale]

def Within (c d a : N M) :=
  Schedule.Before (dep c) (Walk.addr c) d a ∧ Schedule.Before d (S a) (dep c) (S (Walk.addr c))

theorem withinPC (c : Computes o f) (u : Computes o d) (v : Computes o a) :
    Check o (fun i => Within (f i) (d i) (a i)) :=
  (beforePC c.right.right.left c.right.right.right.left u v).both
    (beforePC u v.succ c.right.right.left c.right.right.right.left.succ)

variable (J : Journal C (join w X) e)

def share (k c i : N M) :=
  if Within c ((J.board k).depth i) ((J.board k).left i) then J.amount k i else 0

def size (k c : N M) := Schedule.Clock.units (J.resolution k) (dep c)

theorem resolutionPC (u : Computes C.o f) :
    Computes C.o (fun z => J.resolution (f z)) :=
  MartinLR.Weighted.sigmaPC (F:=fun z => (J.board (f z)).depth) (J.lastPC.ap u).succ
    (J.rowPC (u.ap ident.left) ident.right).right.left.right.right.left

theorem sizePC (u : Computes C.o f) (v : Computes C.o g) :
    Computes C.o (fun z => size J (f z) (g z)) :=
  powerPC ((resolutionPC J u).cut v.right.right.left)

theorem sharePC (u : Computes C.o f) (v : Computes C.o g) (w : Computes C.o a) :
    Computes C.o (fun z => share J (f z) (g z) (a z)) :=
  let c := (J.rowPC u w).right.left.right.right
  (withinPC v c.left c.right.left).choose (powerPC ((resolutionPC J u).cut c.left)) (kon 0)

theorem shareIn (k c : N M) : Inside (share J k c) :=
  (sharePC J (kon k) (kon c) ident).1

def span (a : Fn M) (k : N M) := sigma (J.last k) (fun i => a ((J.board k).idAt i))

theorem spanPC (u : Computes C.o f) (v : Computes C.o g) :
    Computes C.o (fun z => span J g (f z)) :=
  MartinLR.Weighted.sigmaPC (F:=fun z i => g ((J.board (f z)).idAt i)) (J.lastPC.ap u)
    (v.ap (J.rowPC (u.ap ident.left) ident.right).right.right.left.left)

theorem small (u : Inside a) (l : i<J.last k) : a ((J.board k).idAt i) ≤ span J a k :=
  MartinLR.Weighted.summand (a:=fun j => a ((J.board k).idAt j)) (graph_exists ((FnV.fixed u).call
    ((FnV.fixed (J.board k).idPC.1).call (Num.norm (V.root M))))) l

end Visits
end MartinLR.Transfer
