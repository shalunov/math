import MartinLR.Grid.Scheduler
import MartinLR.Transfer.RawScore

/-! Active call identifiers in the deterministic scheduler. A visit
increments the identifier exactly once, including a terminal leaf.
Neither a return nor a skipped child changes it. -/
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
namespace Visits
variable {K X w U Z D : Real M} {e i j z k t x v r : N M} {C : Course M} {a b : Fn M}

def counter (z : N M) := if lo z=0 then lo (lo (hi z)) else lo (lo (hi (hi z)))
def atRoot (J : Journal C U e) (k : N M) := visit (J.board k).top (J.board k).initial 0

theorem counterPC {o : Fn M} (a : Computes o b) : Computes o (fun i => counter (b i)) :=
  (Check.eq a.left (kon 0)).choose a.right.left.left a.right.right.left.left

theorem visit_count (c x t : N M) : counter (visit c x t)=lo x := by
  simp only [counter,visit,lo_cp,hi_cp,nz,ite_false]
theorem done_count (x t : N M) : counter (done x t)=lo x := by
  simp only [counter,done,lo_cp,hi_cp,ite_true]
theorem process_count (c x t : N M) : counter (process c x t)=lo x := by
  simp only [counter,process,lo_cp,hi_cp]
  exact ite_eq_right (sn _)

theorem enter_count (C : Course M) (c x t : N M) :
    counter (C.O.enter c x t)=S (lo x) := by
  unfold Ops.enter
  dsimp only
  split
  · rw [done_count]
    change lo (leaf C.f C.g (cp c x))=_
    rw [leaf_at,storeLeaf,lo_cp]
  split
  · rw [visit_count,Walk.advance,lo_cp]
  rw [process_count,Walk.advance,lo_cp]

theorem change (C : Course M) (z : N M) :
    counter (C.O.step z)=if lo z=1 then S (counter z) else counter z := by
  unfold Ops.step
  dsimp only
  by_cases e : lo z=0
  · rw [ite_eq_left e,ite_eq_right (fun p => nz (p.symm.trans e)),Ops.pop]
    split
    · rw [process_count]
      change lo (reserveOp C.K (resume _ _ (lo (hi z))))=_
      rw [reserve_at,reserve,lo_cp,counter,ite_eq_left e]
    rw [done_count,counter,ite_eq_left e]
  rw [ite_eq_right e,show counter z = lo (lo (hi (hi z))) by rw [counter,ite_eq_right e]]
  split
  · rw [enter_count]
  unfold Ops.splitAt
  dsimp only
  split
  · rw [visit_count]
  rw [done_count]

theorem counter_run (C : Course M) (x : N M) :
    Inside (fun n => counter (C.O.run x n)) :=
  (counterPC (Ops.runPC C.run (kon x) ident)).1

theorem increase (C : Course M) (x : N M) (l : i≤j) :
    counter (C.O.run x i)≤counter (C.O.run x j) := by
  apply Cut.growing (counter_run C x) _ (refl _) l
  intro k _
  rw [Ops.more (show C.O.Effective C.o from C.run),change]
  split
  · exact le_of_lt (next _)
  exact refl _

theorem bound (C : Course M) (l : C.O.Reaches x z) : counter x≤counter z := by
  obtain ⟨t,rfl⟩ := l
  have b := increase C x (zle t)
  rwa [Ops.start (show C.O.Effective C.o from C.run)] at b

theorem find (C : Course M) (a : counter x≤i) (b : i<counter (C.O.run x t)) :
    ∃ j, lo (C.O.run x j)=1 ∧ counter (C.O.run x j)=i := by
  obtain ⟨k,p,q⟩ := Machine.least (P:=fun k => i<counter (C.O.run x k))
    ((Num.const i).lt ((FnV.fixed (counter_run C x)).call (Num.norm (V.root M)))) ⟨t,b⟩
  rcases casesN k with rfl|⟨j,rfl⟩
  · rw [Ops.start (show C.O.Effective C.o from C.run)] at p
    exact (nlt a p).elim
  have v := (total _ _).resolve_right (q j (next j))
  rw [Ops.more (show C.O.Effective C.o from C.run),change] at p
  split at p
  · exact ⟨j,by assumption,anti v (ltS.mp p)⟩
  exact (nlt v p).elim

end Visits
end MartinLR.Transfer
