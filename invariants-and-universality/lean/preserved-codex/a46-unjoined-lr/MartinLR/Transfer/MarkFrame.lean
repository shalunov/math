import MartinLR.Transfer.CutOrder
import MartinLR.Transfer.Fresh
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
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

def Marked (K : Real M) (r b x : N M) :=
  Walk.index b ≠ 0 → recorded r x → Cut.below K (cutOf (lo b)) r → saved r x

def Entered (K : Real M) (r t x : N M) :=
  lo t = 1 → Marked K r (lo (hi t)) x

def Status (K : Real M) (r z : N M) :=
  (lo z=1 → Entered K r (trail z) (dataAt z)) ∧
  (lo z≠0 → lo z≠1 → Marked K r (nodeAt z) (dataAt z))

theorem markedD {B X : Γ → N M} (K : Real M) (r : N M) (b : Num A B) (x : Num A X) :
    IU823FO.D A (fun i => Marked K r (B i) (X i)) :=
  (b.hi.hi.eq (Num.const 0)).neg.imp ((containsD x.hi.hi.lo (Num.const r)).imp
    ((Cut.belowD (RV.const _) b.lo.lo (Num.const r)).imp (containsD x.hi.lo (Num.const r))))

theorem statusD (K : Real M) (r : N M) : LocalPred M (Status K r) := by
  intro Γ A I v
  let x := v.hi.hi.lo
  let t := v.hi.hi.hi
  exact ((v.lo.eq (Num.const _)).imp ((t.lo.eq (Num.const _)).imp
    (markedD K r t.hi.lo x))).and ((v.lo.eq (Num.const _)).neg.imp
    ((v.lo.eq (Num.const _)).neg.imp (markedD K r v.hi.lo x)))

theorem status_visit (c : N M) (h : Entered K r t x) : Status K r (visit c x t) := by
  simp only [Status,visit,trail,dataAt,lo_cp,hi_cp]
  exact ⟨fun _ => h,fun _ p => (p rfl).elim⟩

theorem status_done (K : Real M) (r x t : N M) : Status K r (done x t) := by
  rw [Status,done,lo_cp]
  exact ⟨fun e => (nz e.symm).elim,fun p => (p rfl).elim⟩

theorem status_process (t : N M) (h : Marked K r c x) : Status K r (process c x t) := by
  simp only [Status,process,nodeAt,dataAt,lo_cp,hi_cp]
  exact ⟨fun e => (ne_of_lt (IU823FO.next 1) e.symm).elim,fun _ _ => h⟩

theorem step (C : Course M) (h : Status C.K r z) : Status C.K r (C.O.step z) := by
  unfold Ops.step
  dsimp only
  split
  · unfold Ops.pop
    split
    · apply status_process
      change Marked _ _ _ (reserveOp C.K (resume _ _ _))
      rw [reserve_at]
      intro _ b l
      simp only [onward,frame,lo_cp] at l
      simp only [recorded,support,reserve,hi_cp] at b
      exact (Walk.progress _ _ _ _).2.2 r b l
    exact status_done _ _ _ _
  next m =>
    split
    next e =>
      unfold Ops.enter
      dsimp only
      split
      · exact status_done _ _ _ _
      split
      · apply status_visit
        simpa only [Entered,Marked,trail,dataAt,recorded,saved,support,ledger,Walk.advance,hi_cp] using h.1 e
      apply status_process
      intro q
      exact (q (by rw [Walk.index,frame,hi_cp,hi_cp])).elim
    next e =>
      unfold Ops.splitAt
      dsimp only
      split
      · apply status_visit
        intro _
        rw [Walk.push,hi_cp,lo_cp]
        exact h.2 m e
      exact status_done _ _ _ _

theorem certified (k r n : N M) : Status C.K r (C.O.run (atRoot J k) n) := by
  apply IU823FO.D.ind (r:=fun i => Status C.K r (C.O.run (atRoot J k) i)) _ _ _ n
  · exact statusD _ _ (Ops.runD (active C) (Num.const _) (Num.norm (V.root M)))
  · rw [Ops.start (active C)]
    apply status_visit
    intro a
    rw [lo_zero] at a
    exact (nz a.symm).elim
  intro i h
  rw [Ops.more (active C)]
  exact step C h

theorem protected_rows (p : Branches J k c x t a)
    (h : Active C c x i) (u : i≠0) (b : recorded r (a i)) (d : Cut.below C.K (cutOf c) r) :
    saved r (a i) := by
  obtain ⟨n,g⟩ := (p i h).2.1
  have v := certified J k r n
  rw [g] at v
  have s := v.1 (by rw [visit,lo_cp])
  simp only [Entered,Marked,visit,trail,dataAt,stackAt,Walk.push,frame,Walk.index,hi_cp,lo_cp] at s
  exact s trivial u b d

theorem below_first (p : Branches J k c x t a) (l : Cut.Limit C.K (cutOf c))
    (h : Active C c x i) (u : i≠0) (b : r=0 ∨ recorded r (a i)) (d : Cut.below C.K (cutOf c) r) :
    Cut.below C.K (S (upper C c (a i))) r := by
  obtain ⟨w,_,q⟩ := picked l (a i)
  exact Fresh.prior C.order w q (b.imp_right (fun z => protected_rows J p h u z d)) d

end Book
end Visits
end MartinLR.Transfer

