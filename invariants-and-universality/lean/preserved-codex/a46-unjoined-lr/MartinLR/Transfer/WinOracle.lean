import MartinLR.Transfer.LayoutOracle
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
variable {L : N M → Layout M} {U : N M → Fn M}

theorem PC2.block (h : PC2 o U) (w : Computes o a) (i : Computes o b) :
    Computes o (fun z => Grid.block (U z) (a z) (b z)) :=
  MartinLR.Weighted.sigmaPC (F:=fun z j => U z (b z*a z+j)) w
    (h.call ident.left (((mulPC i w).ap ident.left).add ident.right))

namespace Geometry

theorem wins (d : Geometry o L) (h : PC2 o U) (q : Computes o a) (t : Computes o b)
    (l : Computes o f) (i : Computes o g) :
    Check o (fun z => Wins ((L z).size*a z) (L z).fan
      ((L z).children (b z) (U z) (f z) (g z))) := by
  apply checkEvery _ d.fan
  exact Check.lt ((mulPC d.size q).ap ident.left)
    (mulPC ((mulPC t (d.count l)).ap ident.left)
      (h.next.block ((d.width l).ap ident.left) (((mulPC i d.fan).ap ident.left).add ident.right)))

theorem win (d : Geometry o L) (h : PC2 o U) (q : Computes o a) (t : Computes o b)
    (x : Computes o f) :
    Check o (fun z => (L z).Win (a z) (b z) (U z) (f z)) := by
  let P := fun z l i => (L z).Pick (f z) l i ∧
    Wins ((L z).size*a z) (L z).fan ((L z).children (b z) (U z) l i)
  have r : Check o (fun z => ∃ l, l<(L z).depth ∧ ∃ i, i<(L z).count (S l) ∧ P z l i) := by
    apply checkSome _ d.depth
    apply checkSome _ (d.up.count ident.right.succ)
    exact (d.up.up.pick (x.ap ident.left.left) ident.left.right ident.right).both
      (d.up.up.wins h.next.next (q.ap ident.left.left) (t.ap ident.left.left)
        ident.left.right ident.right)
  apply r.congr
  intro z
  constructor
  · rintro ⟨l,_,i,_,w⟩
    exact ⟨l,i,w⟩
  rintro ⟨l,i,u,v⟩
  exact ⟨l,u.1,i,u.2.1,u,v⟩

theorem failed (d : Geometry o L) (h : PC2 o U) (q : Computes o a) (t : Computes o b)
    (n : Computes o f) (w : Computes o g) :
    Check o (fun z => (L z).Failed (a z) (b z) (f z) (U z) (g z)) := by
  apply Check.both
  · apply Check.both
    · apply checkEvery _ d.size
      exact Check.le (h.call ident.left ident.right) (q.ap ident.left)
    exact Check.le (mulPC (kon 4) (mulPC d.size q))
      (mulPC t (MartinLR.Weighted.sigmaPC (F:=U) d.size h))
  apply checkEvery _ n
  exact (d.up.win h.next (q.ap ident.left) (t.ap ident.left)
    ((w.ap ident.left).look ident.right)).neg

end Geometry
end Test
end Visits
end MartinLR.Transfer
