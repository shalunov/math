import MartinLR.Transfer.ChildPrice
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

variable {h F : Fn M}

def ReadyAt (k c x t j : N M) :=
  let B := J.board k
  j≤J.last k ∧ B.V j=C.P.go (visit c x t) ∧
  Walk.limit x=B.lim ∧ lo B.init≤lo x ∧ Schedule.Before B.baseDepth B.baseAddr (dep c) (Walk.addr c) ∧
    ∀ i, i<j → Schedule.Before (B.depth i) (S (B.left i)) (dep c) (Walk.addr c) ∧
      B.len i ≤ Walk.previous x ∧ B.idAt i < lo x

theorem prior_iff (k c x t : N M) :
    (J.board k).Prior (dep c) (Walk.addr c) x (C.P.go (visit c x t)) ↔ ∃ j, ReadyAt J k c x t j := by
  constructor
  · rintro ⟨j,e,p⟩
    have a : j ≤ J.last k := (total _ _).resolve_right
      (fun b => ne_of_lt (p.2.2.2 _ b).2.1 (J.transcript k).1.2.1)
    exact ⟨j,a,e,p.1,p.2.1,p.2.2.1,fun i h => (p.2.2.2 i h).2.2⟩
  rintro ⟨j,a,e,v,b,u,w⟩
  refine ⟨j,e,v,b,u,fun i h => ?_⟩
  have l := tll h a
  exact ⟨J.known (le_of_lt l),((J.transcript k).1.2.2 i l).2,w i h⟩

theorem readyPC (k : N M) (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o f) (j : Computes C.o g) :
    Check C.o (fun z => ReadyAt J k (a z) (b z) (f z) (g z)) := by
  let B := J.board k
  have v := C.active.go.ap ((kon 1).pair (c.pair (x.pair t)))
  apply Check.both (Check.le j (kon _))
  apply Check.both (Check.eq (B.vPC.ap j) v)
  apply Check.both (Check.eq x.right.right.right.right.left (kon _))
  apply Check.both (Check.le (kon _) x.left)
  apply Check.both (beforePC (kon _) (kon _) c.right.right.left c.right.right.right.left)
  apply checkEvery _ j
  exact (beforePC (B.dPC.ap ident.right) (B.aPC.ap ident.right).succ
    (c.ap ident.left).right.right.left (c.ap ident.left).right.right.right.left).both
    ((Check.le (B.lenPC.ap ident.right) (x.ap ident.left).right.right.right.left).both
      (Check.lt (B.idPC.ap ident.right) (x.ap ident.left).left))

def Present (k c x t i p : N M) :=
  let y := lo p
  let a := branchAt C c (lo x) i y
  let b := stackAt C c (lo x) i y t
  lo x < lo y ∧ entry J k (lo (hi p))=visit a y b ∧ ReadyAt J k a y b (hi (hi p))

theorem presentPC (k c x t : N M) (i : Computes C.o f) (p : Computes C.o g) :
    Check C.o (fun z => Present J k c x t (f z) (g z)) := by
  have u := C.run.disp.ap (keyPC (kon c) p.left)
  have b := (kon c).pair ((kon (lo x)).pair i)
  have a := partPC b u
  have s := (kon 1).pair (b.pair (u.prev.left.prev.pair (kon t)))
  exact (Check.lt (kon _) p.left.left).both ((Check.eq (entryPC J (kon k) p.right.left)
    ((kon 1).pair (a.pair (p.left.pair s)))).both
      (readyPC J k a p.left s p.right.right))

end Visits
end MartinLR.Transfer
