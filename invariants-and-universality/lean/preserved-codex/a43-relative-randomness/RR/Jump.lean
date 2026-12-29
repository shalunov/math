import RR.Stack
import RR.Completeness
import RR.Cone
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
namespace RR
noncomputable section
open scoped Classical

theorem jump_semi (x : Tape) : Semi (tapeOracle x) (fun k => jumpTape x k = true) := by
  simp only [jumpTape_spec,← records_exact,records]
  apply semi_ex
  apply semi_ex
  exact semi_check ((check_valid .right).and (check_row .right
    ((Compiler.prim Compiler.stack_pr _).comp (projL (projL .left)))
    (projR (projL .left)) (projR .left)))

theorem jump_ce (x : Tape) : DegreeCE x (jumpTape x) := by
  obtain ⟨e,h⟩ := (Prediction.semi_iff _ _).mp (jump_semi x)
  exact ⟨e,congrArg actualDegree h⟩

/-- Pointwise completeness for the actual Chapter 8 jump and tests. -/
theorem relative_complete {x y : Tape} (le : ActualTuringLe x y)
    (ce : DegreeCE x y) (rnd : RandomBelow x y) :
    actualDegree y = actualDegree (jumpTape x) :=
  (actualDegree_eq_iff _ _).mpr
    ⟨ce.upper,Prediction.complete_ce le ce rnd _ (jump_ce x)⟩

theorem Cone.inter {P Q : Tape → Prop} (p : Cone P) (q : Cone Q) :
    Cone (fun x => P x ∧ Q x) := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  obtain ⟨t,ht,hu⟩ := tape_cones_meet a b
  exact ⟨t,fun x h => ⟨ha x (ActualTuringLe.trans ht h),hb x (ActualTuringLe.trans hu h)⟩⟩

theorem jump_on_cone {f : Tape → Tape}
    (le : Cone (fun x => ActualTuringLe x (f x)))
    (rnd : Cone (fun x => RandomBelow x (f x)))
    (ce : Cone (fun x => DegreeCE x (f x))) :
    Cone (fun x => actualDegree (f x) = actualDegree (jumpTape x)) := by
  obtain ⟨b,hb⟩ := le.inter (rnd.inter ce)
  refine ⟨b,fun x hx => ?_⟩
  obtain ⟨a,b,c⟩ := hb x hx
  exact relative_complete a c b

end
end RR
