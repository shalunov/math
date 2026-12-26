import IU922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality.HKLColoring
open MeasureTheory

#print Brief922.pref
#print Brief922.rc
#print Brief922.an
#print Brief922.delta
#print Brief922.anNat
#print Brief922.cut
#print Brief922.eff
#print Brief922.good
#print Brief922.goal
#print InvariantsUniversality.HKLColoring.Smooth
#print IU922.F
#print IU922.E
#print IU922.proj
#print IU922.prod
#print IU922.C
#print IU922.N
#print IU922.analytic
#print IU922.Below
#print InvariantsUniversality.Effective.KW922Eval.Condition
#print IU922.Supports
#print InvariantsUniversality.Effective.KW922Eval.D
#print IU922.requirement
#print IU922.Numerical.Stage.record
#print IU922.Numerical.Stage.pick
#check IU923.printed_refinement_9_2_3
#check IU922.simultaneous_with_witnesses
#check IU922.simultaneous_effective_uniformization
#print axioms IU922.simultaneous_with_witnesses
#print axioms IU922.simultaneous_effective_uniformization
example : ∃ (E : Setoid X) (N : Set X),
    delta E.r ∧ ¬Smooth E ∧ rc N ∧
    (∀ x y, E.r x y → x ∈ N → y ∈ N) ∧
    ¬ Smooth (Setoid.comap (fun x : N => x.val) E) ∧
    ∀ P : X → X → Prop, delta P →
      (∀ x y, E.r x y → P x = P y) → good P →
      ∃ s : X → X, delta (fun x y => s x = y) ∧
        (∀ x, P x (s x)) ∧
        (∀ x y, E.r x y → s x = s y) ∧
        ∃ a : X, ∀ x ∈ N, s x = a :=
  IU922.simultaneous_effective_uniformization
