import FirstJump.ShiftedBridge
import FirstJump.Borel

/-! Theorem 1 and the first-jump interval corollary for Borel lifts.
The separate internal AD interface does not use a Borel lift. -/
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
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable {H : ActualDegrees → ActualDegrees}

theorem adjoins_borel {f : Tape → Tape} (hf : Measurable f) (u : Lift H f)
    (d : Cone (At H ActualTuringLe)) (t : Cofinal (At H Tested)) :
    Recovery.Adjoins H := by
  obtain ⟨low,minima⟩ := Shifted.lift_inputs u d
    (Shifted.cofinal_iv_degree d (criterion_cofinal d t))
  have all := RR.cone_of_cofinal (Shifted.everyMinimum_borel hf)
    (fun e => Shifted.everyMinimum_invariant u.invariant e) minima
  obtain ⟨b,k⟩ := Shifted.adjoin_borel hf u.invariant (Shifted.everyMinimum_strict all low)
  refine ⟨b,fun x hx y hy => ?_⟩
  exact (k x hx).mono fun R h =>
    (u _).trans (h.trans (Shifted.join_congr ((u x).symm.trans hy) rfl))

/-- The hard implication. No program for one representative in terms
of another is required as part of the input. -/
theorem tested_to_jump (h : ∃ f, Measurable f ∧ Lift H f)
    (d : Cone (At H ActualTuringLe)) (t : Cofinal (At H Tested)) :
    Cone (At H AboveJump) := by
  obtain ⟨f,hf,u⟩ := h
  obtain ⟨F,a,j,C,y,q,est,k⟩ :=
    Shifted.iv_degree_borel hf u d (criterion_cofinal d t)
  exact Shifted.recover_selected q est
    (fun v => ⟨f (y v),u _,k v⟩) (adjoins_borel hf u d t) d

theorem borel : BorelTheorem := by
  intro H h d
  have close := tested_to_jump h d
  have step := nonbase_to_tested d
  exact ⟨⟨jump_shared,fun s => close (step (shared_to_nonbase s))⟩,
    ⟨shared_to_nonbase,fun n => jump_shared (close (step n))⟩,
    ⟨step,fun t => shared_to_nonbase (jump_shared (close t))⟩⟩

theorem interval_lower (a : Cone (At H Interval)) : Cone (At H ActualTuringLe) := by
  obtain ⟨b,k⟩ := a
  exact ⟨b,fun x t => by obtain ⟨y,e,l,_⟩ := k x t; exact ⟨y,e,l⟩⟩

theorem borel_interval : BorelInterval := by
  intro H h a
  exact (interval_cases h a).imp_right fun s =>
    upper_eq a ((borel H h (interval_lower a)).1.mpr (cone_cofinal s))

theorem borel_strict_interval (h : ∃ f, Measurable f ∧ Lift H f)
    (a : Cone (At H (fun x y => RR.Strict x y ∧ ActualTuringLe y (jumpTape x)))) :
    Cone (fun x => H (actualDegree x) = actualDegree (jumpTape x)) := by
  have int : Cone (At H Interval) := by
    obtain ⟨b,k⟩ := a
    exact ⟨b,fun x t => by obtain ⟨y,e,l,u⟩ := k x t; exact ⟨y,e,l.1,u⟩⟩
  refine (borel_interval H h int).resolve_left fun i => ?_
  obtain ⟨b,k⟩ := i.inter a
  obtain ⟨e,y,v,l,_⟩ := k b (ActualTuringLe.refl _)
  exact l.2 ((actualDegree_eq_iff _ _).mp (v.symm.trans e)).1

end
end FirstJump
