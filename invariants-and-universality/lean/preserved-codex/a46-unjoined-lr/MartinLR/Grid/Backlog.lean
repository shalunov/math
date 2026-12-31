import MartinLR.Grid.Tracked
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 240000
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

variable {D A₀ T : Real M} {clock b' Q : Fn M} {H' : Catalogue w}

def backlog (k j : N M) :=
  if j = 0 then (J.board k).initial else (J.board k).afterState (pred j)

theorem linked (l : i ≤ J.last k) : (J.board k).Linked i :=
  ((J.board k).tracked (J.atRoot k) (J.runs _ _) (J.transcript k).1).2 i l

theorem tail_eq (l : i ≤ J.last k) :
    Board.dataTail ((J.board k).beforeState i) = Board.dataTail (J.backlog k i) := by
  rw [(J.linked l).2.2,Board.previousTail,backlog]
  split
  · rfl
  rfl

theorem returns (k) :
    Board.dataTail (J.states (S k)) = Board.dataTail ((J.board k).afterState (J.last k)) := by
  have h := ((J.board k).tracked (J.atRoot k) (J.runs _ _) (J.transcript k).1).1
  rw [J.next,finish,Board.dataTail,hi_cp,hi_cp];exact h

theorem previous_eq (l : i ≤ J.last k) :
    previous ((J.board k).beforeState i) = previous (J.backlog k i) :=
  congrArg (fun x => lo (hi x)) (J.tail_eq l)

theorem log_prior (l : i ≤ J.last k) :
    Walk.transcript ((J.board k).beforeState i) = Walk.transcript (J.backlog k i) :=
  congrArg (fun x => hi (hi (hi x))) (J.tail_eq l)

theorem entered (l : i ≤ J.last k) :
    let D := J.board k
    Entry (join w X) e (D.depth i) (D.left i) (previous (J.backlog k i))
      (D.idAt i) (Walk.exponent (nodeAt (J.row k i))) D.ht (D.len i) := by
  dsimp only
  rw [←J.previous_eq l,←(J.known l).2.2.2.1]
  exact ⟨_,J.left_time l,rfl⟩
end Journal
end Schedule.Replay
end MartinLR.Grid
