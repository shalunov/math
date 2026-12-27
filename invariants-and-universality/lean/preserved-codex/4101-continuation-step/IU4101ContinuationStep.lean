import IU4101ClosedPathFreeze

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101PhysicalFreeze IU4101FrozenAncestors IU4101FreezeRoster
open IU4101SingleMatching IU4101SingleTreeDock IU4101FiniteTreeExtension IU4101TemporaryTreeCompletion
open IU4101ClosedPathFreeze IU4102.Native Classical
noncomputable section
namespace IU4101ContinuationStep
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 21000

/-- Install the next demanded digit of an actual old source path
opposite a new target extension, with all earlier actual prefixes
already matched. This constructs and preserves the original physical
completion. It never assumes a global action moving the new paths. -/
theorem actual_continuation_step {P : RawPlan M} {L W U x y : M.obj}
    (trees : AddressTrees M.omega P.a L W) (act : TreeAction M.omega P.a L W U)
    {w r d : N M} (old : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (ar : active P r) (lr : IU4102.lim (rank P.I r))
    (gx : IU4103.maps x M.omega M.omega) (gy : IU4103.maps y M.omega M.omega)
    (earlier : ∀ n : N M, n < d → Meets w (slot P L W r x n) (slot P L W r y n))
    (fromFree : ¬ SourceUsed w (slot P L W r x d))
    (toFree : ¬ TargetUsed w (slot P L W r y d)) :
    let v := appendPair w (slot P L W r x d) (slot P L W r y d)
    Pre w v ∧ ClosedShape P L W v ∧
      ∃ V : M.obj, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V v := by
  let a := slot P L W r x d
  let b := slot P L W r y d
  let h := lo a
  have rankEq : lo a = lo b := by simp only [a,b,slot,lo_cp]
  have ah : active P h := active_slot trees ar lr x d
  obtain ⟨_,_,cand,_,_,_⟩ := slot_locates trees ar lr gx d
  change IU4102.rel L (rank P.I r) d.v (rank P.I h) at cand
  have fit : a = cp h (hi a) := (IU4101DenseMixed.pair_split a).symm
  have fit' : b = cp h (hi b) := (IU4101DenseMixed.pair_split b).symm.trans
    (congrArg (fun t => cp t (hi b)) rankEq.symm)
  have parents : d = 0 ∨ ∃ (i : M.obj) (p q : N M),
      PhysicalParent M.omega P.a L W (rank P.I h) (hi a).v i p.v ∧
      PhysicalParent M.omega P.a L W (rank P.I h) (hi b).v i q.v ∧
      IU4102.rel U i p.v q.v := by
    rcases casesN d with zero|⟨d',eq⟩
    · exact .inl zero
    · refine .inr ?_
      have rd : d' < d := eq.symm ▸ next d'
      have xpa := slot_parent trees ar lr gx d' (original_succ d')
      have ypa := slot_parent trees ar lr gy d' (original_succ d')
      rw [← eq] at xpa ypa
      let p := slot P L W r x d'
      let q := slot P L W r y d'
      have ap : active P (lo p) := active_slot trees ar lr x d'
      have ep : lo p = lo q := by simp only [p,q,slot,lo_cp]
      have mt := earlier d' rd
      have readU := com p q mt _ (active_mem ap) ap
      change Parent P.a L W P.I a p at xpa
      change Parent P.a L W P.I b q at ypa
      unfold Parent at xpa ypa
      rw [← rankEq,← ep] at ypa
      exact ⟨_,hi p,hi q,xpa,ypa,readU⟩
  obtain ⟨V,act',done⟩ := actual_addressed_step trees (active_mem ar) ah cand act com
    old.2.1 old.1.2.1 (fit ▸ fromFree) (fit' ▸ toFree) parents
  let v := appendPair w a b
  have done' : Completes P.a P.I V v := by
    change Completes P.a P.I V (appendPair w a b)
    rw [fit,fit']
    exact done
  have newActive (i j : N M) (ij : Meets v i j) : active P (lo i) := by
    rcases (meets_append _ _ _ _ _).mp ij with o|⟨rfl,_⟩
    · exact old.2.2 i j o
    · exact ah
  have rel : Respects P V v := by
    intro i j ij
    have r := newActive i j ij
    have e : SameRank i j := by
      rcases (meets_append _ _ _ _ _).mp ij with o|⟨rfl,rfl⟩
      · exact old.1.2.1 _ _ o
      · exact rankEq
    exact ⟨e,done' i j ij _ (active_mem r) r⟩
  obtain ⟨consistent,safe⟩ := respects_coherence act' rel
  refine ⟨append_pre _ _ _,⟨⟨consistent,fun i j ij => (rel i j ij).1,safe⟩,?_,newActive⟩,V,act',done'⟩
  intro i j ij z za zi u ua n e f ef ne desc
  rcases (meets_append _ _ _ _ _).mp ij with o|⟨left,right⟩
  · obtain ⟨k,mt⟩ := old.2.1 _ _ o z za zi u ua n e f ef ne desc
    exact ⟨k,meets_mono (append_pre _ _ _) mt⟩
  · have rz := (active_read zi).1
    rw [left,rankEq] at rz
    rw [right,← rz] at desc
    obtain ⟨nd,pin⟩ := target_ancestor_slot trees ar lr gy d ua ef ne desc
    rcases nd with equal|less
    · have e' : b = cp e f := by simpa only [equal,b] using pin
      exact ⟨a,(meets_append _ _ _ _ _).mpr (.inr ⟨rfl,e'.symm⟩)⟩
    · exact ⟨_,meets_mono (append_pre _ _ _) (pin ▸ earlier n less)⟩

end IU4101ContinuationStep
