import MartinLR.Grid.Identifiers
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 220000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Journal
variable (J : Journal C (join w X) e)

def label (k j : N M) :=
  let D := J.board k
  cp (D.len j) (cp (Walk.exponent (nodeAt (D.V j))) (cp D.lim (rightAt C.f (D.V j))))
def blank (i : N M) := cp (8*(i+0+S (3*0)+4)) (cp 0 (cp 0 0))
def header (i : N M) := if J.allocated i then J.label (lo (J.coords i)) (hi (J.coords i)) else blank i
def HeaderRule (f : Fn M) := ∀ i,
  8*(i+lo (hi (f i))+S (3*lo (hi (hi (f i))))+4) ≤ lo (f i)

theorem labelPC (k : Computes C.o B) (j : Computes C.o V) :
    Computes C.o (fun z => J.label (B z) (V z)) := by
  have v := J.rowPC k j
  have l := (J.basePC.ap k).add (mulPC (kon 3) (C.active.power.ap k))
  have s := C.active.query.ap (v.right.left.right.right.left.pair v.right.left.right.right.right.left.succ)
  exact (C.active.sizePC' v).pair (v.right.left.right.left.pair (l.pair s))

theorem headerPC : Computes C.o J.header := by
  have b := (mulPC (o:=C.o) (kon 8)
    (((ident.add (kon 0)).add (kon (S (3*0)))).add (kon 4))).pair (kon (cp 0 (cp 0 0)))
  exact (J.allocatedPC ident).choose (J.labelPC J.coordsPC.left J.coordsPC.right) b

theorem header_at (a : j ≤ J.last k) :
    J.header ((J.board k).idAt j) = J.label k j := by
  rw [header,ite_eq_left (J.has a),J.identifies a,lo_cp,hi_cp]

theorem rule : HeaderRule J.header := by
  intro i
  by_cases b : J.allocated i
  · obtain ⟨k,_,j,_,l,rfl⟩ := b
    rw [J.header_at l]
    simp only [label,lo_cp,hi_cp]
    have y := (length_rule C.f (nodeAt ((J.board k).V j)) (dataAt ((J.board k).V j))).2.1
    rw [(J.known l).2.2.2.1] at y
    exact y
  rw [header,ite_eq_right b]
  simp only [blank,lo_cp,hi_cp]
  exact refl _

theorem terminal_blank (k) :
    hi (hi (hi (J.header ((J.board k).idAt (J.last k))))) = 0 := by
  rw [J.header_at (refl _),label,hi_cp,hi_cp,hi_cp]
  exact Walk.terminal J.crossed (c:=nodeAt ((J.board k).V (J.last k))) (J.transcript k).1.2.1
end Journal
end Schedule.Replay
end MartinLR.Grid
