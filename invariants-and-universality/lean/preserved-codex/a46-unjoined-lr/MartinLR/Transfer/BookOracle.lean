import MartinLR.Transfer.WinOracle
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

structure BookPC (o : Fn M) (B : N M → Layout.Book M) : Prop where
  slots : Computes o (fun z => (B z).slots)
  wt : ∀ {f g a : Fn M}, Computes o f → Computes o g → Computes o a →
    Computes o (fun z => (B (f z)).weight (g z) (a z))
  tr : ∀ {f g a : Fn M}, Computes o f → Computes o g → Computes o a →
    Computes o (fun z => (B (f z)).trace (g z) (a z))

namespace BookPC
variable {B : N M → Layout.Book M}

theorem up (v : BookPC o B) : BookPC o (fun z => B (lo z)) :=
  ⟨v.slots.ap ident.left,fun k => v.wt k.left,fun k => v.tr k.left⟩

theorem bill (v : BookPC o B) (d : Geometry o L) (q : Computes o a) (t : Computes o b)
    (n : Computes o f) (w : Computes o g) (i : Computes o K') (j : Computes o L') :
    Computes o (fun z => (L z).bill (B z) (a z) (b z) (f z) (K' z) (L' z) (g z)) := by
  apply mulPC (v.wt ident i j)
  apply bitPC
  apply d.failed (U:=fun z => (B z).trace (cp (K' z) (L' z))) _ q t n w
  exact v.tr ident.left ((i.pair j).ap ident.left) ident.right

theorem row (v : BookPC o B) (d : Geometry o L) (q : Computes o a) (t : Computes o b)
    (n : Computes o f) (w : Computes o g) (i : Computes o K') :
    Computes o (fun z => (L z).charge (B z) (a z) (b z) (f z) (K' z) (g z)) :=
  MartinLR.Weighted.sigmaPC (F:=fun z j => (L z).bill (B z) (a z) (b z) (f z) (K' z) j (g z)) v.slots
    (v.up.bill d.up (q.ap ident.left) (t.ap ident.left) (n.ap ident.left) (w.ap ident.left)
      (i.ap ident.left) ident.right)

theorem loss (v : BookPC o B) (d : Geometry o L) (q : Computes o a) (t : Computes o b)
    (n : Computes o f) (w : Computes o g) :
    Check o (fun z => (L z).Loss (B z) (a z) (b z) (f z) (g z)) :=
  Check.lt (mulPC (kon 4) (mulPC d.size q))
    (mulPC t (MartinLR.Weighted.sigmaPC
      (F:=fun z i => (L z).charge (B z) (a z) (b z) (f z) i (g z)) d.size
      (v.up.row d.up (q.ap ident.left) (t.ap ident.left) (n.ap ident.left) (w.ap ident.left)
        ident.right)))

theorem exceptionPC (v : BookPC o B) (d : Geometry o L) (q : Computes o a) (t : Computes o b)
    (n : Computes o f) (w : Computes o g) :
    Check o (fun z => (L z).Exception (B z) (a z) (b z) (f z) (g z)) :=
  orPC (d.collision n w) (v.loss d q t n w)

end BookPC
end Test
end Visits
end MartinLR.Transfer
