import MartinLR.Transfer.ChildBoundary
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

variable {d a' q : N M}

def InPart (c i j d a : N M) :=
  Schedule.Before (Flow.level c i) (Flow.cell c i j) d a ∧
  Schedule.Before d (S a) (Flow.level c i) (S (Flow.cell c i j))

theorem inParent (v : InPart c i j d a') (l : j<pow (Flow.block c i)) : Within c d a' := by
  refine ⟨earlier_trans (scaled _ _ _).1 (earlier_trans (stretch_mono _ (leP _ _)) v.1),
    earlier_trans v.2 ?_⟩
  have b := split_before (Walk.addr c) (Flow.block c i) _ _ l
  rw [bound_end] at b
  exact earlier_trans (stretch_mono _ b) (scaled _ _ _).2

theorem disjoint (v : InPart c i j d a') (w : InPart c i q d a') : j=q := by
  have bad {j q} (p : InPart c i j d a') (g : InPart c i q d a') (a : j<q) : False := by
    have l := earlier_trans p.2 (earlier_trans (stretch_mono _ (split_before _ _ _ _ a)) g.1)
    exact nlt l (stretch_lt d (IU823FO.next _))
  rcases total j q with (e|e)|e
  · exact e
  · exact (bad v w e).elim
  exact (bad w v e).elim

theorem place (h : i<J.last k) (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c))
    (u : Within c ((J.board k).depth i) ((J.board k).left i)) :
    ∃ j, j<pow (Flow.block c (lo x)) ∧
      InPart c (lo x) j ((J.board k).depth i) ((J.board k).left i) := by
  let a := (J.board k).left i
  let d := (J.board k).depth i
  let b := Flow.block c (lo x)
  let P := fun j => Schedule.Before (Flow.level c (lo x)) (Flow.cell c (lo x) j) d a
  have p : P 0 := by
    unfold P Flow.cell
    rw [bound_start]
    exact earlier_trans (scaled _ _ _).2 u.1
  have q : ¬P (pow b) := by
    unfold P Flow.cell
    rw [show b=Flow.block c (lo x) from rfl,bound_end]
    intro g
    exact nlt (earlier_trans u.2 (earlier_trans (scaled _ _ _).1 g))
      (stretch_lt d (IU823FO.next _))
  obtain ⟨j,s,m⟩ := Machine.least (P:=fun j => ¬P j)
    (Board.beforeD (Num.const _) ((Num.const _).add (Num.norm (IU823FO.V.root M)))
      (Num.const _) (Num.const _)).neg ⟨_,q⟩
  rcases casesN j with rfl|⟨j,rfl⟩
  · exact (s p).elim
  have r : S j≤pow b := (total _ _).resolve_right (fun g => m _ g q)
  refine ⟨j,Sle.mp r,not_not.mp (m j (IU823FO.next _)),?_⟩
  rw [Flow.cell,←bound_step]
  rcases r with e|e
  · rw [e,bound_end]
    exact earlier_trans u.2 (scaled _ _ _).1
  exact gap J h v l e s

theorem livePart (h : i<J.last k) (l : j<pow (Flow.block c q))
    (u : InPart c q j ((J.board k).depth i) ((J.board k).left i)) :
    live C.Z (dep c) (Walk.addr c) (Flow.block c q) j := by
  refine ⟨l,rankCross (((J.transcript k).1.2.2 i h).2) (fun b => ?_)⟩
  exact nlt (earlier_trans b u.1) (stretch_lt _ (IU823FO.next _))

end Visits
end MartinLR.Transfer
