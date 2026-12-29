import RR.Interfaces
open scoped Stream'.Discrete
open Set MeasureTheory Descriptive GaleStewartGame
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.ConeGame8111
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)
namespace RR
noncomputable section

def testGame (P : Tape → Prop) : GaleStewartGame.Game ℕ where
  tree := board (3/4) (1/8)
  payoff := {r | P (join (x r.val, z r.val))}

theorem game_borel {P : Tape → Prop} (h : MeasurableSet {u | P u}) :
    MeasurableSet[borel _] (testGame P).payoff := by
  let _ : MeasurableSpace (Tree.body (board (3/4) (1/8))) := borel _
  let _ : BorelSpace (Tree.body (board (3/4) (1/8))) := ⟨rfl⟩
  have hx : Measurable x := Measurable.of_eval fun n =>
    (measurable_of_countable bit).comp (readAt_measurable (2*n+1))
  have hz : Measurable z := Measurable.of_eval fun n =>
    (measurable_of_countable bit).comp (readAt_measurable (2*(n+1)))
  have hj : Measurable (fun r => join (x r, z r)) := join_continuous.measurable.comp (hx.prodMk hz)
  let f : Tree.body (board (3/4) (1/8)) → Run := fun r => r.val
  have hv : Continuous f := continuous_subtype_val
  have hm : Measurable f := hv.measurable
  exact h.preimage (hj.comp hm)

theorem cone_of_cofinal {P : Tape → Prop} (h : MeasurableSet {u | P u})
    (hi : ∀ {a b}, actualDegree a = actualDegree b → P a → P b)
    (cof : ∀ b, ∃ a, ActualTuringLe b a ∧ P a) : Cone P := by
  obtain ⟨p,S,hw⟩ := GaleStewartGame.borel_determinacy (G := testGame P) (RR.game_borel h) pruned
  cases p with
  | zero =>
    refine ⟨strategyCode S,fun t ht => ?_⟩
    obtain ⟨_,hz⟩ := playZero_code S t ht
    obtain ⟨w,hw',he⟩ := hw ((follows_iff S _).mp (playZero_follows S t))
    change P (join (x w.val,z w.val)) at hw'
    rw [he,playZero_x S t] at hw'
    exact hi ((actualDegree_eq_iff _ _).mpr ⟨join_upper (ActualTuringLe.refl t) hz, (join_projects _ _).1⟩) hw'
  | one =>
    obtain ⟨t,ht,hp⟩ := cof (strategyCode S)
    obtain ⟨r,hr,hz,_,_,hx⟩ := playOne_code S t ht (fun _ => ∅)
      (by intro n; simp [ClopenCode.carrier]) (.const _)
    obtain ⟨w,hw',he⟩ := hw ((follows_iff S _).mp hr)
    change ¬ P (join (x w.val,z w.val)) at hw'
    rw [he,hz] at hw'
    exact False.elim (hw' (hi ((actualDegree_eq_iff _ _).mpr
      ⟨(join_projects _ _).2,join_upper hx (ActualTuringLe.refl _)⟩) hp))

theorem random_cone {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f)
    (cof : ∀ b, ∃ a, ActualTuringLe b a ∧ RandomBelow a (f a)) :
    Cone (fun x => RandomBelow x (f x)) :=
  cone_of_cofinal (random_borel hf) (fun e => random_invariant hi e) cof

end
end RR
