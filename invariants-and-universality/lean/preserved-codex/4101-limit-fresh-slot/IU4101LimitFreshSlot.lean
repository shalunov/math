import IU4101CanonicalLimitRoster
import IU4101FreeFreshMatch

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitLocation IU4101LimitActualPath IU4101CanonicalLimitRoster
open IU4101CanonicalLimitPacket IU4101SingleMatching IU4101SingleTreeDock IU4101FiniteTreeExtension
open IU4101FreeSlotAction IU4101FreeFreshMatch IU4101TemporaryTreeCompletion IU4101LookupBank
open IU4102.Native Classical
noncomputable section
namespace IU4101LimitFreshSlot
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 140000000
set_option maxRecDepth 27000

def pathScalar (P : RawPlan M) (L W B C E D : M.obj) (r w j : N M) :=
  lo (hi (codeAt P L W B C E D r (hi (lo (look w j)))))

def limitCap (P : RawPlan M) (L W B C E D : M.obj) (r w : N M) :=
  stack (pathScalar P L W B C E D r w) (lo w)

theorem path_scalar_code (P : RawPlan M) (L W B C E : M.obj)
    {D : Γ → M.obj} {r w j : Γ → N M} (dD : V A D)
    (dr : Num A r) (dw : Num A w) (dj : Num A j) :
    Num A (fun t => pathScalar P L W B C E (D t) (r t) (w t) (j t)) :=
  (code_at_code P L W B C E dD dr (dw.look dj).lo.hi).hi.lo

/-- Every canonical branch with a last-start scalar above all old
source labels is an actually unused original slot, even though
the first-occurrence enumeration can assign it a different
physical number from its code. -/
theorem fresh_limit_slot {P : RawPlan M} {L W B C E D z : M.obj}
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {w pref m free : N M} (big : limitCap P L W B C E D r w < m) :
    ∃ k : N M, rankedBranch P L W B C E D r k = branch P L W B C E D r pref m free ∧
      ¬ SourceUsed w (cp r k) := by
  let v := branch P L W B C E D r pref m free
  let q := cp pref (cp m free)
  obtain ⟨_,_,reads,onto⟩ := limit_roster_actual (B:=B) (C:=C) (E:=E) (D:=D) trees zz allocated ar lr
  have e : branchAt P L W B C E D r q = v := by simp only [q,v,branchAt,lo_cp,hi_cp]
  obtain ⟨k,kval⟩ := (onto v).mpr ⟨q,e⟩
  have kEq := (reads k).symm.trans kval
  have bEq : lo (hi (codeAt P L W B C E D r k)) = m := by
    have obs := physical_branch_recovers_scalar trees zz allocated ar lr (kEq.trans e.symm)
    rw [show lo (hi q) = m by simp only [q,lo_cp,hi_cp]] at obs
    exact obs
  refine ⟨k,kEq,?_⟩
  rintro ⟨a,j,jw,e'⟩
  have bound := stack_traces_bound (graph_exists (path_scalar_code P L W B C E (V.const D)
    (Num.const r) (Num.const w) (Num.norm (V.root M)))) jw
  change pathScalar P L W B C E D r w j ≤ limitCap P L W B C E D r w at bound
  rw [pathScalar,e',lo_cp,hi_cp,bEq] at bound
  exact nlt bound big

/-- Limits are not themselves addressed rungs in the original
triple-spaced diagram, so after choosing the correct full branch
the vertex matching uses the true free-slot action. -/
theorem fresh_limit_append {P : RawPlan M} {L W B C E D z U : M.obj}
    (trees : AddressTrees M.omega P.a L W) (zz : IU4102.void z)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {w pref m free l : N M} (big : limitCap P L W B C E D r w < m)
    (act : TreeAction M.omega P.a L W U) (old : ClosedShape P L W w)
    (com : Completes P.a P.I U w) (freshTarget : ¬ TargetUsed w (cp r l)) :
    ∃ k : N M, rankedBranch P L W B C E D r k = branch P L W B C E D r pref m free ∧
      let v := appendPair w (cp r k) (cp r l)
      Pre w v ∧ ClosedShape P L W v ∧ ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V v := by
  obtain ⟨k,h,fresh⟩ := fresh_limit_slot trees zz allocated ar lr big
  have fr : unaddressed P.a L (rank P.I r) := by
    rintro ⟨i,n,_,ni⟩
    exact lr.2 (tripleRankIsSucc P.H P.hw zz (allocated _ _ _ ni))
  exact ⟨k,h,free_fresh_match ar fr act old com fresh freshTarget⟩

end IU4101LimitFreshSlot
