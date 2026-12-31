import MartinLR.Transfer.ActionCode
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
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

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
def ticketSigns (f : Fn M) (q l z : N M) :=
  tab (lanesAt J q) (fun i => f (pos J q l z i))
def line (f : Fn M) (q l : N M) :=
  tab ((layoutAt J q).count (S l)) (ticketSigns J f q l)
def packet (f : Fn M) (q : N M) :=
  tab ((layoutAt J q).depth) (line J f q)

theorem signsPC (v : Computes C.o f) (w : Computes C.o a) (d : Computes C.o b)
    (p : Computes C.o g) :
    Computes C.o (fun r => ticketSigns J f (a r) (b r) (g r)) := by
  apply Computes.tab (r:=fun r i => f (pos J (a r) (b r) (g r) i)) ((lanesPC J).ap w)
  exact v.ap (posPC J (w.ap ident.left) (d.ap ident.left) (p.ap ident.left) ident.right)

theorem linePC (v : Computes C.o f) (w : Computes C.o a) (d : Computes C.o b) :
    Computes C.o (fun r => line J f (a r) (b r)) := by
  apply Computes.tab (r:=fun r => ticketSigns J f (a r) (b r))
    ((geometryPC ((nodePC J).ap w) w).count d.succ)
  exact signsPC J v (w.ap ident.left) (d.ap ident.left) ident.right

theorem packetPC (v : Computes C.o f) : Computes C.o (packet J f) := by
  apply Computes.tab (r:=line J f) (geometryPC (nodePC J) ident).depth
  exact linePC J v ident.left ident.right

theorem packet_read (v : Computes C.o f) (w : Entry J O T q j l z) (d : i<lanesAt J q) :
    signs (look (look (packet J f q) l) z) i ↔ f (pos J q l z i)=1 := by
  have g := ((entry_iff J O).mp w).2.2.1.2.2
  rw [signs,packet,layoutAt,look_tab (linePC J v (kon q) ident).1 g.1,
    line,layoutAt,look_tab (signsPC J v (kon q) (kon l) ident).1 g.2.1,
    ticketSigns,look_tab (v.ap (posPC J (kon q) (kon l) (kon z) ident)).1 d]

end Slots
end Book
end Visits
end MartinLR.Transfer
