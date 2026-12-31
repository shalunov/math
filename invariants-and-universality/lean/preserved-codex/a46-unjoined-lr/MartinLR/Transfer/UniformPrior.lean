import MartinLR.Transfer.SpoilCost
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

theorem readyAll (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o f) (j : Computes C.o g) :
    Check C.o (fun z => ReadyAt J (K' z) (a z) (b z) (f z) (g z)) := by
  have v := C.active.go.ap ((kon 1).pair (c.pair (x.pair t)))
  let p := J.statesPC.ap k
  let r := recentPC p
  apply Check.both (Check.le j (J.lastPC.ap k))
  apply Check.both (Check.eq (J.rowPC k j) v)
  apply Check.both (Check.eq x.right.right.right.right.left (powerPC' (C.active.power.ap k) p))
  apply Check.both (Check.le p.left x.left)
  apply Check.both (beforePC r.right.right.left r.right.right.right.left c.right.right.left
    c.right.right.right.left)
  apply checkEvery _ j
  let row := J.rowPC (k.ap ident.left) ident.right
  exact (beforePC row.right.left.right.right.left row.right.left.right.right.right.left.succ
    (c.ap ident.left).right.right.left (c.ap ident.left).right.right.right.left).both
    ((Check.le (C.active.sizePC' row) (x.ap ident.left).right.right.right.left).both
      (Check.lt row.right.right.left.left (x.ap ident.left).left))

theorem presentAll (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o F') (i : Computes C.o f) (p : Computes C.o g) :
    Check C.o (fun z => Present J (K' z) (a z) (b z) (F' z) (f z) (g z)) := by
  have u := C.run.disp.ap (keyPC c p.left)
  have b := c.pair (x.left.pair i)
  have a := partPC b u
  have s := (kon 1).pair (b.pair (u.prev.left.prev.pair t))
  exact (Check.lt x.left p.left.left).both ((Check.eq (entryPC J k p.right.left)
    ((kon 1).pair (a.pair (p.left.pair s)))).both
      (readyAll J k a p.left s p.right.right))

def nameAt (i r : N M) :=
  cp (lo (hi (hi (config J i)))) (cp (hi (point J i)) r)

theorem namePC (i : Computes C.o f) (r : Computes C.o g) :
    Computes C.o (fun z => nameAt J (f z) (g z)) :=
  ((configPC J).ap i).right.right.left.pair (((pointPC J).ap i).right.pair r)

def Locate (k c x t j : N M) := ∃ i, i<lo (J.states (S k)) ∧
  ∃ r, r<S (J.last k) ∧ Present J k c x t j (nameAt J i r)

theorem locatePC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o F') (j : Computes C.o f) :
    Check C.o (fun z => Locate J (K' z) (a z) (b z) (F' z) (f z)) := by
  apply checkSome _ (J.statesPC.ap k.succ).left
  apply checkSome _ (J.lastPC.ap (k.ap ident.left)).succ
  exact presentAll J (k.ap ident.left.left) (c.ap ident.left.left) (x.ap ident.left.left)
    (t.ap ident.left.left) (j.ap ident.left.left) (namePC J ident.left.right ident.right)

theorem found (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c))
    (a : Active C c x j) : Locate J k c x t j := by
  obtain ⟨y,h,⟨n,w⟩,_,_,b⟩ := child_call J v l a
  obtain ⟨r,g⟩ := (prior_iff J k _ _ _).mp b
  have z := asVisit J w
  refine ⟨lo y,z.high,r,ltS.mpr g.1,?_⟩
  have e : entry J k n=visit (branchAt C c (lo x) j y) y (stackAt C c (lo x) j y t) := w
  simp only [nameAt,config_at J z,selected_at J z,e,visit,lo_cp,hi_cp,Present]
  exact ⟨h,trivial,g⟩

end Visits
end MartinLR.Transfer
