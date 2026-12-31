import MartinLR.Grid.Journal
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 370000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Journal
variable (J : Journal C U e)

theorem extended (Z : Real M) (l : p ≤ d) :
    Before p (rank Z p) d (rank Z d) := by
  obtain ⟨b,rfl⟩ := apart l
  have g := (scaled p (rank Z p) b).1
  have t : rank Z p * pow b ≤ rank Z (plus p b) := by
    rw [←mul_eq,power_right];exact rankLower _ _ _
  exact earlier_trans g (stretch_mono _ t)

theorem common (l : p ≤ d) (b : Before p (rank Z p) d a) (u : a ≤ rank Z d)
    (h : rank Y d = a) : rank Y p = rank Z p := by
  obtain ⟨m,rfl⟩ := apart l
  have r : rank Y p ≤ rank Z p := (rankLe _ _ m _).mp (ll (rankLower _ _ _) (ll (.inl h) u))
  apply Or.resolve_right r
  intro t
  apply nlt _ t
  apply (rankLe _ _ m _).mp
  rw [h]
  unfold Before at b
  rw [comm p m,stretch_assoc] at b
  exact (total _ _).resolve_right fun q => nlt b (stretch_lt p q)

theorem basePC : Computes C.o (fun k => (J.board k).baseDepth) :=
  (recentPC J.statesPC).right.right.left

theorem nextDepth (i) :
    (J.board (S i)).baseDepth = (J.board i).depth (J.last i) := by
  change dep (recent (J.states (S i))) = _
  rw [J.next,recent_finish,(J.transcript i).2.2.1];rfl

theorem below (l : i < k) :
    (J.board i).depth (J.last i) ≤ (J.board k).baseDepth := by
  rw [←J.nextDepth]
  apply Cut.growing J.basePC.1 _ (refl k) (Sle.mpr l)
  intro j _
  rw [J.nextDepth]
  exact ll (leP _ _) (J.transcript j).1.1.2.1

theorem originEq (k) : (J.board k).baseAddr = rank C.Z (J.board k).baseDepth := J.atRoot k

theorem earlier_root (q : j ≤ J.last k) (l : i < k) :
    Before ((J.board i).depth (J.last i)) ((J.board i).left (J.last i))
      ((J.board k).depth j) ((J.board k).left j) := by
  have a := (J.known q).2.2.1
  rw [J.originEq] at a
  rw [show (J.board i).left (J.last i) = _ from (J.transcript i).1.2.1]
  exact earlier_trans (extended _ (J.below l)) a

theorem order (l : i ≤ k) (a : j ≤ J.last i) :
    C.P.Ordered C.f C.g (J.choices k) i j := by
  intro m q
  rw [J.points l,J.points l]
  exact ((J.known a).2.2.2.2.2 m q).1

theorem shape (l : j ≤ J.last k) :
    C.P.Shape C.f C.g (J.choices k) k j := by
  have v := J.known l
  have b : (J.board k).left j < pow ((J.board k).depth j) := llt v.1 (rank_bound _ _)
  simp only [Shape,J.points (refl k),J.history _ k (fun _ => J.choices_at) (refl _)]
  refine ⟨b,v.2.1,J.order (refl k) l,fun i t => ?_⟩
  rw [J.choices_at t,J.points (le_of_lt t)]
  refine ⟨J.order (le_of_lt t) (refl _),J.below t,?_⟩
  have g := J.earlier_root l t
  have z : (J.board i).left (J.last i) = rank C.Z ((J.board i).depth (J.last i)) :=
    (J.transcript i).1.2.1
  rw [z] at g
  have dep' := ll (J.below t) (ll (leP _ _) v.2.1)
  exact (common (Y:=sample (wordAt ((J.board k).V j))) dep' g v.1
    (Observations.alphabetCodes _ _ b).2).trans z.symm
end Journal
end Schedule.Replay
end MartinLR.Grid
