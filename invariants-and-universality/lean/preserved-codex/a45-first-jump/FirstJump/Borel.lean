import FirstJump.Ordinary
import FirstJump.Generic
import RR.Borel

open Set MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR (At Cone Lift)
namespace FirstJump
noncomputable section
variable {H : ActualDegrees → ActualDegrees}

theorem random_below_jump : Cone (fun x => RR.RandomBelow x (jumpTape x)) :=
  (RR.borel jumpTape measurable_jumpTape jump_invariant
    ⟨fun _ => false,fun x _ => ⟨le_jumpTape x,jump_strict x⟩⟩).1

theorem jump_shared_cone (h : Cone (At H AboveJump)) : Cone (At H Shared) := by
  obtain ⟨b,hb⟩ := h.inter random_below_jump
  refine ⟨b,fun x u => ?_⟩
  obtain ⟨⟨y,e,k⟩,r,l,m⟩ := hb x u
  exact ⟨y,e,r,m,l,l.trans k⟩

/-- Theorem 1 (i) implies (ii). No lift of H is needed for this arrow. -/
theorem jump_shared (h : Cone (At H AboveJump)) : Cofinal (At H Shared) :=
  cone_cofinal (jump_shared_cone h)

theorem interval_cases (h : ∃ f, Measurable f ∧ Lift H f) (a : Cone (At H Interval)) :
    Cone (fun x => H (actualDegree x) = actualDegree x) ∨ Cone (At H Shared) := by
  have d : Cone (At H ActualTuringLe) := by
    obtain ⟨b,k⟩ := a
    exact ⟨b,fun x t => by obtain ⟨y,e,l,_⟩ := k x t; exact ⟨y,e,l⟩⟩
  exact (dichotomy h d).imp_right fun g => share_in_interval a (RR.borel_degree H h g).1

open Generic in
theorem prescribed_witness
    (h : Cone (fun b => H (actualDegree b) = actualDegree (jumpTape b))) :
    Cone (fun b => ∀ y, H (actualDegree b) = actualDegree y →
      ∀ g, MeetsDense (jumpTape y) g →
      ∃ r, MartinLofRelative (join (b,g)) r ∧
        (∀ v, H (actualDegree (join (b,g))) = actualDegree v → ActualTuringLe r v) ∧
        ComputableApproximation (join (y,g)) r (fun _ => r) ∧
        {e | Coincides b (fun _ => r) e}.Finite) := by
  obtain ⟨c,u⟩ := (h.inter random_below_jump).inter (prescribed h)
  refine ⟨c,fun b l y t g k => ?_⟩
  obtain ⟨⟨e,r,a,m⟩,_⟩ := u (join (b,g)) (l.trans (join_projects _ _).1)
  exact ⟨r,m,fun v p => a.trans ((actualDegree_eq_iff _ _).mp (e.symm.trans p)).1,
    ((u b l).2 y t g k).2.2 _ e r m a⟩
end
end FirstJump
