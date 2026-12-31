import MartinLR.Grid.Record
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 410000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Board
variable {D : Board C}

variable (D : Board C)
def top := Walk.root D.exp D.init
def initial := prepare D.exp D.init

theorem rootDepth : dep D.top = D.baseDepth := by
  simp only [top,Walk.root,dep,Walk.node,baseDepth,depthAt,hi_cp,lo_cp]
theorem rootAddr : addr D.top = D.baseAddr := by
  simp only [top,Walk.root,addr,Walk.node,baseAddr,hi_cp,lo_cp]
theorem rootDeep : Deep C.K D.baseDepth D.exp D.ht D.top := by
  refine ⟨?_,.inr ⟨.inl D.rootDepth.symm,.inl ?_,?_⟩⟩
  · simp only [top,Walk.root,Walk.height,Walk.node,Walk.power,ht,lim,baseDepth,depthAt,hi_cp]
  · simp only [top,Walk.root,Walk.exponent,Walk.node,lo_cp,hi_cp]
  intro n
  exact ⟨S n,next n,.inl (by simp only [top,Walk.root,Walk.node,cutOf,lo_cp])⟩

theorem startHere :
    D.Prior (dep D.top) (addr D.top) D.initial (C.P.go (visit D.top D.initial 0)) := by
  rw [rootDepth,rootAddr]
  refine ⟨0,start C.active.stepPC.1 _,?_,?_,earlier_eq _ _,fun _ l => False.elim (lt0 _ l)⟩
  · simp only [initial,prepare,Walk.limit,lo_cp,hi_cp,Walk.power,lim,baseDepth,depthAt]
  rw [initial,prepare,lo_cp];exact refl _

/-- Completion of the exact deterministic root using the same stack
and support actions as both branches of the reader. -/
theorem play (u : Guarded U C.Z e C.f) (a : Ends C.Z (recent D.init))
    (q : C.O.Reaches (visit D.top D.initial 0) (done y 0)) :
    ∃ j, D.Last j ∧ C.P.endAt C.f (D.V j) = done y 0 ∧
      recent y = nodeAt (D.V j) ∧ previous y = D.len j ∧ D.idAt j < lo y := by
  have g := Flow.solve (D.flow u) (lo D.top) (hi D.top) D.initial 0
  rw [full_pair] at g
  have t : addr D.top = rank C.Z (dep D.top) := root_ends a D.exp
  obtain ⟨v,r,w⟩ := g D.rootDeep (.inl t) D.startHere
  have h := w.2 t
  rw [Ops.unique C.run r q,C.endDone] at h
  exact h

theorem Last.unique {D : Board C} (a : D.Last i) (b : D.Last j) : i = j := by
  rcases total i j with (l|l)|l
  · exact l
  · exact False.elim (ne_of_lt (b.2.2 i l).2 a.2.1)
  exact False.elim (ne_of_lt (a.2.2 j l).2 b.2.1)
theorem Last.known {D : Board C} (a : D.Last j) (l : i ≤ j) : D.Listed i := by
  rcases l with rfl|l
  · exact a.1
  exact (a.2.2 _ l).1

end Board
end Schedule.Replay
end MartinLR.Grid
