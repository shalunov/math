import MartinLR.Transfer.LastLimit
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

def Starts (k c : N M) :=
  ∃ i, i≤J.last k ∧ dep c ≤ (J.board k).depth i ∧
    Schedule.Before (dep c) (Walk.addr c) ((J.board k).depth i) ((J.board k).left i) ∧
    Schedule.Before ((J.board k).depth i) ((J.board k).left i) (dep c) (Walk.addr c)

def HasStart (k β : N M) :=
  ∀ c x t, cutOf c = β → AtCall J k c x t → Starts J k c

theorem hasStartD (k : N M) : LocalPred M (HasStart J k) := by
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
  let d := (FnV.fixed (J.board k).dPC.1).call i
  let a := (FnV.fixed (J.board k).aPC.1).call i
  let q := c.up.up.up.hi.hi
  exact (i.le (Num.const _)).and ((q.lo.le d).and
    ((Board.beforeD q.lo q.hi.lo d a).and (Board.beforeD d a q.lo q.hi.lo)))

theorem branchDepth (C : Course M) (c i j z : N M) :
    dep (branchAt C c i j z)=Flow.level c i := by
  simp only [branchAt,Walk.part,Walk.node,frame,dep,Flow.level,Walk.bits,Flow.block,lo_cp,hi_cp]

theorem branchLeft (C : Course M) (c i j z : N M) :
    Walk.addr (branchAt C c i j z)=Flow.cell c i j := by
  simp only [branchAt,Walk.part,Walk.node,frame,Walk.addr,Flow.cell,Walk.bits,Walk.index,
    Flow.block,lo_cp,hi_cp]

theorem branchCut (C : Course M) (c i j z : N M) :
    cutOf (branchAt C c i j z)=S (hi (pred (C.δ (Walk.key c z)))) := by
  simp only [branchAt,Walk.part,Walk.node,cutOf,lo_cp]

theorem first_boundary (k β : N M) : HasStart J k β := by
  apply Cut.induction C.order (hasStartD J k)
  intro β ih c x t e v
  subst β
  by_cases b : C.δ (Walk.key c x)=0
  · obtain ⟨i,l,g,_⟩ := leaf_position J v b
    obtain ⟨d,a,_⟩ := Board.data_fields g
    exact ⟨i,l,.inl d.symm,by rw [d,a]; exact earlier_eq _ _,by rw [d,a]; exact earlier_eq _ _⟩
  by_cases d : lo (pred (C.δ (Walk.key c x)))=0
  · have q := ih _ (Cut.smaller (C.impl.dispatch.get c x) b) _ _ _
      (by simp only [Walk.child,Walk.node,cutOf,lo_cp]) (next_call J v b d)
    simpa only [Starts,Walk.child,Walk.node,Walk.addr,dep,lo_cp,hi_cp] using q
  have l : Cut.Limit C.K (cutOf c) := by
    rcases C.impl.dispatch.get c x with v|⟨_,_,a⟩|u
    · exact (b v.2).elim
    · rw [a,pred_s,lo_cp] at d
      exact (d rfl).elim
    exact u.1
  have z := (live_iff v.2.2.1 (Flow.block c (lo x)) 0).mpr ⟨pow_pos _,zle _⟩
  obtain ⟨y,_,g⟩ := child_call J v l z
  have q := ih _ (Cut.smaller (C.impl.dispatch.get c y) (dispatch_limit l y).1)
    _ _ _ (branchCut _ _ _ _ _) g
  simp only [Starts,branchDepth,branchLeft,Flow.level,Flow.cell,bound_start] at q
  obtain ⟨i,h,m,p,r⟩ := q
  exact ⟨i,h,ll (leP _ _) m,earlier_trans (scaled _ _ _).1 p,earlier_trans r (scaled _ _ _).2⟩

theorem starts (v : AtCall J k c x t) : Starts J k c :=
  first_boundary J k _ c x t rfl v

end Visits
end MartinLR.Transfer
