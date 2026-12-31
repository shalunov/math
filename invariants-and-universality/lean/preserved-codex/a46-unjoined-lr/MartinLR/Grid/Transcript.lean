import MartinLR.Grid.Backlog
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 295000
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

theorem log_start (k) :
    Walk.transcript (J.backlog k 0) = Walk.transcript (J.states k) ∧
      support (J.backlog k 0) = support (J.states k) := by
  simp only [backlog,ite_true,Board.initial,prepare,Walk.transcript,support,hi_cp,lo_cp]
  exact ⟨rfl,rfl⟩

theorem log_step (l : i ≤ J.last k) :
    let D := J.board k
    Walk.transcript (J.backlog k (S i)) =
    cp (item (nodeAt (J.row k i)) (D.idAt i) (D.len i) (J.stopAt k i))
      (Walk.transcript (J.backlog k i)) := by
  dsimp only
  rw [show J.backlog k (S i) = (J.board k).afterState i by
    rw [backlog,ite_eq_right (sn _),pred_s]]
  rw [Board.afterState,(log_entry _ _ _ _).2.2.2.2,J.log_prior l]
  rfl

theorem log_end (k) :
    Walk.transcript (J.states (S k)) = Walk.transcript (J.backlog k (S (J.last k))) ∧
    support (J.states (S k)) = support (J.backlog k (S (J.last k))) := by
  rw [show J.backlog k (S (J.last k)) = (J.board k).afterState (J.last k) by
    rw [backlog,ite_eq_right (sn _),pred_s]]
  exact ⟨congrArg (fun x => hi (hi (hi x))) (J.returns k),congrArg lo (J.returns k)⟩

theorem support_prior (l : i ≤ J.last k) (r) :
    recorded r ((J.board k).beforeState i) ↔ recorded r (J.backlog k i) := by
  unfold recorded
  rw [show support ((J.board k).beforeState i) = support (J.backlog k i) from
    congrArg lo (J.tail_eq l)]

theorem support_step (eq : C.g = lists H'.rows X) (l : i < J.last k) (r) :
    let D := J.board k
    recorded r (J.backlog k (S i)) ↔ recorded r (J.backlog k i) ∨
      ∃ m, D.len i ≤ m ∧ m ≤ J.stopAt k i ∧
      ∃ j, j ≤ D.len i ∧ j ≤ D.lim ∧ contains (H'.rows (Catalogue.keyAt X (D.len i) j m)) r := by
  dsimp only
  rw [show J.backlog k (S i) = (J.board k).afterState i by
    rw [backlog,ite_eq_right (sn _),pred_s]]
  have g := Walk.on_complete J.crossed C.active.support (c:=nodeAt (J.row k i))
    ((J.transcript k).1.2.2 i l).2 ((J.board k).beforeState i) r
  rw [(J.linked (le_of_lt l)).2.1,J.support_prior (le_of_lt l)] at g
  apply g.trans
  rw [eq]
  simp only [lists,Catalogue.keyAt,hi_cp,lo_cp]
  rfl

theorem support_terminal (k r) :
    recorded r (J.backlog k (S (J.last k))) ↔ recorded r (J.backlog k (J.last k)) := by
  have g := Walk.on_terminal J.crossed C.g (c:=nodeAt (J.row k (J.last k)))
    (J.transcript k).1.2.1 ((J.board k).beforeState (J.last k)) r
  rw [show J.backlog k (S (J.last k)) = (J.board k).afterState (J.last k) by
    rw [backlog,ite_eq_right (sn _),pred_s]]
  exact g.trans (J.support_prior (refl _) r)
end Journal
end Schedule.Replay
end MartinLR.Grid
