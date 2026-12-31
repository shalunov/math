import MartinLR.Transfer.BranchOracle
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

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

namespace Test
theorem orPC {P Q : N M → Prop} (p : Check o P) (q : Check o Q) :
    Check o (fun z => P z ∨ Q z) :=
  (p.neg.both q.neg).neg.congr fun i => by grind

theorem bitPC {P : N M → Prop} (p : Check o P) : Computes o (fun z => Grid.bit (P z)) := by
  refine (p.choose (kon 1) (kon 0)).cong fun i => ?_
  unfold Grid.bit
  split <;> rfl

theorem volumePC (w : Computes o a) (n : Computes o b) :
    Computes o (fun z => volume (a z) (b z)) :=
  loop (s:=fun z _ x => times (a z) x) n (kon 1) (mulPC (w.ap ident.left) ident.right.right)

def PC2 (o : Fn M) (F : N M → Fn M) := Computes o (fun i => F (lo i) (hi i))
variable {U : N M → Fn M}

theorem PC2.call (u : PC2 o U) (k : Computes o a) (i : Computes o b) :
    Computes o (fun z => U (a z) (b z)) :=
  ((show Computes o _ from u).ap (k.pair i)).cong fun _ => by rw [lo_cp,hi_cp]

theorem PC2.next (u : PC2 o U) : PC2 o (fun z => U (lo z)) :=
  u.call ident.left.left ident.right

structure Geometry (o : Fn M) (L : N M → Layout M) : Prop where
  top : Computes o (fun z => (L z).tops)
  fan : Computes o (fun z => (L z).fan)
  depth : Computes o (fun z => (L z).depth)

namespace Geometry
variable {L : N M → Layout M}
theorem pull (d : Geometry o L) (k : Computes o f) : Geometry o (fun z => L (f z)) :=
  ⟨d.top.ap k,d.fan.ap k,d.depth.ap k⟩

theorem up (d : Geometry o L) : Geometry o (fun z => L (lo z)) := d.pull ident.left

theorem width (d : Geometry o L) (i : Computes o a) :
    Computes o (fun z => (L z).width (a z)) := volumePC d.fan i
theorem count (d : Geometry o L) (i : Computes o a) :
    Computes o (fun z => (L z).count (a z)) :=
  mulPC d.top (volumePC d.fan (d.depth.cut i))

theorem size (d : Geometry o L) : Computes o (fun z => (L z).size) :=
  mulPC d.top (d.width d.depth)

theorem pick (d : Geometry o L) (x : Computes o a) (l : Computes o b) (i : Computes o f) :
    Check o (fun z => (L z).Pick (a z) (b z) (f z)) := by
  let w := d.width l.succ
  apply (Check.lt l d.depth).both
  apply (Check.lt i (d.count l.succ)).both
  apply checkSome _ w
  exact Check.eq (x.ap ident.left) (((mulPC l d.size).ap ident.left).add
    (((mulPC i w).ap ident.left).add ident.right))

theorem inTop (d : Geometry o L) (x : Computes o a) (k : Computes o b) :
    Check o (fun z => (L z).InTop (a z) (b z)) := by
  let w := d.width d.depth
  apply checkSome _ d.depth
  apply checkSome _ (w.ap ident.left)
  exact Check.eq (x.ap ident.left.left) ((mulPC ident.left.right d.up.up.size).add
    (((mulPC k w).ap ident.left.left).add ident.right))

theorem shared (d : Geometry o L) (x : Computes o a) (y : Computes o b) :
    Check o (fun z => (L z).Shared (a z) (b z)) := by
  apply checkSome _ d.top
  exact (d.up.inTop (x.ap ident.left) ident.right).both (d.up.inTop (y.ap ident.left) ident.right)

theorem collision (d : Geometry o L) (n : Computes o a) (w : Computes o b) :
    Check o (fun z => Collision (L z).Shared (a z) (b z)) := by
  apply checkSome _ n
  apply checkSome _ ident.right
  let v := w.ap ident.left.left
  exact d.up.up.shared (v.look ident.right) (v.look ident.left.right)

end Geometry
end Test
end Visits
end MartinLR.Transfer
