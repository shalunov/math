import MartinLR.Transfer.BranchOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 2100000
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

theorem first_live (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c)) :
    AtCall J k (branchAt C c (lo x) 0 (Walk.advance x)) (Walk.advance x)
      (stackAt C c (lo x) 0 (Walk.advance x) t) := by
  have z := (live_iff v.2.2.1 (Flow.block c (lo x)) 0).mpr ⟨pow_pos _,zle _⟩
  obtain ⟨r,b⟩ := start_limit J v l
  have a := (Flow.active _ _ _ _).mpr z
  refine ⟨Ops.chain C.run r (Ops.one C.run ?_),v.2.1.split _ _ _,?_,?_⟩
  · have h : Walk.index (frame c (lo x) 0) < pow (Walk.bits (frame c (lo x) 0)) ∧
        C.O.gate (frame c (lo x) 0)=1 := a
    rw [Ops.process_eq,Ops.splitAt,ite_eq_left h]
    simp only [stackAt,branchAt,frame,lo_cp]
    rfl
  · rw [branchLeft,branchDepth]; exact z.2
  rw [Flow.Current,Course.resumePos,resumeAt,ite_eq_left (And.intro rfl a.1)] at b
  change (J.board k).Prior _ _ _ _ at b
  rw [branchLeft,branchDepth]
  simpa only [enterPart,branchAt,stackAt,frame,lo_cp] using b

def Landing (k c x : N M) :=
  ∃ i, i≤J.last k ∧ C.O.Reaches (atRoot J k) ((J.board k).V i) ∧
    lo ((J.board k).V i)=1 ∧ hi (dataAt ((J.board k).V i))=hi x ∧
    Schedule.Before (dep c) (Walk.addr c) ((J.board k).depth i) ((J.board k).left i) ∧
    Schedule.Before ((J.board k).depth i) ((J.board k).left i) (dep c) (Walk.addr c)

def Arrives (k β : N M) :=
  ∀ c x t, cutOf c=β → AtCall J k c x t → Landing J k c x

theorem arrivesD (k : N M) : LocalPred M (Arrives J k) := by
  intro Γ A V b
  let c := Num.norm (IU823FO.V.last A)
  let x := Num.norm (IU823FO.V.last A.up)
  let t := Num.norm (IU823FO.V.last A.up.up)
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  apply (c.lo.up.up.eq b.up.up.up).imp
  apply (callD J k c.up.up x.up t).imp
  apply IU823FO.D.exN
  let i := Num.norm (IU823FO.V.last A.up.up.up)
  let z := (FnV.fixed (J.board k).vPC.1).call i
  let d := (FnV.fixed (J.board k).dPC.1).call i
  let a := (FnV.fixed (J.board k).aPC.1).call i
  let q := c.up.up.up.hi.hi
  exact (i.le (Num.const _)).and ((Ops.reachesD C.run (Num.const _) z).and
    ((z.lo.eq (Num.const _)).and ((z.hi.hi.lo.hi.eq x.up.up.hi).and
    ((Board.beforeD q.lo q.hi.lo d a).and (Board.beforeD d a q.lo q.hi.lo)))))

theorem arrival (k β : N M) : Arrives J k β := by
  apply Cut.induction C.order (arrivesD J k)
  intro β ih c x t e v
  subst β
  by_cases b : C.δ (Walk.key c x)=0
  · obtain ⟨i,l,g,_⟩ := leaf_position J v b
    obtain ⟨d,a,_⟩ := Board.data_fields g
    refine ⟨i,l,g.symm ▸ v.1,?_,?_,by rw [d,a]; exact earlier_eq _ _,by rw [d,a]; exact earlier_eq _ _⟩
    · rw [g,visit,lo_cp]
    simp only [g,dataAt,visit,lo_cp,hi_cp]
  by_cases d : lo (pred (C.δ (Walk.key c x)))=0
  · have q := ih _ (Cut.smaller (C.impl.dispatch.get c x) b) _ _ _
      (by simp only [Walk.child,Walk.node,cutOf,lo_cp]) (next_call J v b d)
    simpa only [Landing,Walk.child,Walk.node,Walk.addr,dep,Walk.advance,lo_cp,hi_cp] using q
  have l : Cut.Limit C.K (cutOf c) := by
    rcases C.impl.dispatch.get c x with v|⟨_,_,a⟩|u
    · exact (b v.2).elim
    · rw [a,pred_s,lo_cp] at d
      exact (d rfl).elim
    exact u.1
  have q := ih _ (Cut.smaller (C.impl.dispatch.get c (Walk.advance x))
    (dispatch_limit l (Walk.advance x)).1) _ _ _ (branchCut _ _ _ _ _) (first_live J v l)
  simp only [Landing,branchDepth,branchLeft,Flow.level,Flow.cell,bound_start,Walk.advance,hi_cp] at q
  obtain ⟨i,h,m,f,g,p,r⟩ := q
  exact ⟨i,h,m,f,g,earlier_trans (scaled _ _ _).1 p,earlier_trans r (scaled _ _ _).2⟩

theorem landing (v : AtCall J k c x t) : Landing J k c x :=
  arrival J k _ _ _ _ rfl v

end Visits
end MartinLR.Transfer

