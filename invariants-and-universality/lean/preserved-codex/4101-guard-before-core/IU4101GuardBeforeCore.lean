import IU4101FrozenSplitTrial

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitLocation IU4101LimitPrefixCylinder IU4101PathGuardCore
open IU4101SignedBasis IU4101FiniteBasis IU4101RenderedObservation IU4101TemporaryTreeCompletion
open IU4101OrderedNumericWords IU4101TemporaryCoreGuard IU4102.Native Classical
noncomputable section
namespace IU4101GuardBeforeCore
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 95000000
set_option maxRecDepth 23000

/-- This exact original signed window exists before asking any
dense open to meet it. In particular its witness can be passed to
the full finite exact-payload section argument instead of merely
intersecting an open set in the unrestricted space. -/
theorem pre_guard {P : RawPlan M} {C R : M.obj} (basis : Refined P C R)
    {v : M.obj} (vp : M.mem v P.X) (bits paths : N M)
    (ranks : ∀ j : N M, j < lo paths →
      active P (lo (look paths j)) ∧ IU4102.lim (rank P.I (lo (look paths j)))) :
    ∃ w : N M, IU4102.row R w.v v ∧
      ∀ t, IU4102.row R w.v t →
        (∀ j : N M, j < lo bits → (IU4102.row P.O (look bits j).v t ↔ IU4102.row P.O (look bits j).v v)) ∧
          ∀ j k : N M, j < lo paths → k < hi (hi (look paths j)) →
            read M (rawPath (rank P.I (lo (look paths j))) t (lo (hi (look paths j)))) k.v =
            read M (rawPath (rank P.I (lo (look paths j))) v (lo (hi (look paths j)))) k.v := by
  let old := signedWord P v bits
  let p := pathRows P v paths
  have nl : lo p = lo paths := lo_tab _ _
  refine ⟨guard P old p (lo p),?_,?_⟩
  · apply (guard_solves basis old p (lo p) v).mpr
    refine ⟨(signed_word_exact basis v v bits).mpr ⟨vp,fun _ _ => Iff.rfl⟩,?_⟩
    intro j jh
    have h : j < lo paths := nl ▸ jh
    obtain ⟨a,l⟩ := ranks j h
    rw [prefixRow,path_rows_read P v paths h,takenRow,lo_cp,hi_cp,lo_cp,hi_cp]
    apply (limit_prefix_cylinder basis a l _ _ v).mpr
    refine ⟨vp,fun k kh => (path_digits_read vp a l _ _ ?_).symm⟩
    rwa [show lo (pathDigits P v (lo (look paths j)) (lo (hi (look paths j))) (hi (hi (look paths j)))) =
      hi (hi (look paths j)) from lo_tab _ _] at kh
  · intro t ht
    obtain ⟨tb,path⟩ := (guard_solves basis old p (lo p) t).mp ht
    refine ⟨((signed_word_exact basis v t bits).mp tb).2,?_⟩
    intro j k jh kh
    have h : j < lo p := nl.symm ▸ jh
    obtain ⟨a,l⟩ := ranks j jh
    have gt := path j h
    rw [prefixRow,path_rows_read P v paths jh,takenRow,lo_cp,hi_cp,lo_cp,hi_cp] at gt
    have eq := (limit_prefix_cylinder basis a l _ _ t).mp gt
    have kl : k < lo (pathDigits P v (lo (look paths j)) (lo (hi (look paths j))) (hi (hi (look paths j)))) :=
      (show lo (pathDigits P v (lo (look paths j)) (lo (hi (look paths j))) (hi (hi (look paths j)))) =
        hi (hi (look paths j)) from lo_tab _ _).symm ▸ kh
    exact (eq.2 k kl).trans (path_digits_read vp a l _ _ kh)

end IU4101GuardBeforeCore
