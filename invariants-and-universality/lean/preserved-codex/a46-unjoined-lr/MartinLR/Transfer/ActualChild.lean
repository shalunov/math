import MartinLR.Transfer.ActualCall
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

def branchAt (C : Course M) (c i j y : N M) :=
  Walk.part (frame c i j) (C.δ (Walk.key c y))
def stackAt (C : Course M) (c i j y t : N M) :=
  Walk.push (frame c i j) (C.δ (Walk.key c y)) t

theorem dispatch_limit (l : Cut.Limit C.K (cutOf c)) (x : N M) :
    C.δ (Walk.key c x)≠0 ∧ lo (pred (C.δ (Walk.key c x)))≠0 := by
  have d := C.impl.dispatch.get c x
  have z := Ops.no_zero C.order l d
  refine ⟨z,?_⟩
  rcases d with q|⟨_,p,_⟩|⟨_,_,_,_,_,_,q⟩
  · exact (z q.2).elim
  · exact (Cut.no_both p l).elim
  rw [q,pred_s,lo_cp]
  exact sn _

theorem start_limit (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c)) :
    C.O.Reaches (atRoot J k) (process (frame c (lo x) 0) (Walk.advance x) t) ∧
      ((J.board k).flow J.crossed).Current c (lo x) 0 (Walk.advance x) t := by
  obtain ⟨z,e⟩ := dispatch_limit l x
  refine ⟨Ops.chain C.run v.1 (Ops.one C.run ?_),?_⟩
  · rw [Ops.visit_eq,Ops.enter]
    exact (ite_eq_right z).trans (ite_eq_right e)
  have r := v.2.2.2
  have sm := C.impl.next.step C.goStep (visitTick _ _ _ c x t)
  rw [Replay.descend,ite_eq_right z,ite_eq_right e] at sm
  rw [sm] at r
  have h : 1 = (1:N M) ∧ Walk.index (frame c (lo x) 0) < pow (Walk.bits (frame c (lo x) 0)) :=
    ⟨rfl,by rw [Walk.index,frame,hi_cp,hi_cp];exact pow_pos _⟩
  rw [Flow.Current,Course.resumePos,resumeAt,ite_eq_left h,Flow.cell,bound_start]
  exact Board.forward (scaled _ _ _).1 (advancing x) r

theorem child_call (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c))
    (g : live C.Z (dep c) (Walk.addr c) (Flow.block c (lo x)) j) :
    ∃ y, lo x < lo y ∧ AtCall J k (branchAt C c (lo x) j y) y (stackAt C c (lo x) j y t) := by
  let L := (J.board k).flow J.crossed
  obtain ⟨r,b⟩ := start_limit J v l
  obtain ⟨y,q,d⟩ := Flow.through (L:=L) (n:=j) v.2.1 l (fun _ _ => Flow.solve L _) b
    (fun a p => ⟨IU823FO.trans p g.1,tll (Sle.mp (split_before _ _ _ _ p)) g.2⟩)
  have m := bound C q
  rw [process_count,process_count,Walk.advance,lo_cp] at m
  refine ⟨y,Sle.mp m,Ops.chain C.run (Ops.chain C.run r q) (Ops.one C.run ?_),?_,?_,?_⟩
  · have a : Walk.index (frame c (lo x) j) < pow (Walk.bits (frame c (lo x) j)) ∧
        C.O.gate (frame c (lo x) j)=1 := (Flow.active _ _ _ _).mpr g
    change C.O.step _ = _
    rw [Ops.process_eq,Ops.splitAt,ite_eq_left a]
    simp only [stackAt,branchAt,frame,lo_cp]
    rfl
  · exact v.2.1.split _ _ _
  · simpa only [branchAt,Walk.part,frame,dep,Walk.addr,Walk.node,Walk.index,Walk.bits,
      Flow.block,lo_cp,hi_cp] using g.2
  have a := (Flow.active _ _ _ _).mpr g
  rw [Flow.Current,Course.resumePos,resumeAt,ite_eq_left (And.intro rfl a.1)] at d
  change (J.board k).Prior _ _ _ _ at d
  simpa only [enterPart,branchAt,stackAt,Walk.part,frame,dep,Walk.addr,Walk.node,Walk.index,Walk.bits,
    Flow.cell,Flow.level,Flow.block,lo_cp,hi_cp] using d

end Visits
end MartinLR.Transfer
