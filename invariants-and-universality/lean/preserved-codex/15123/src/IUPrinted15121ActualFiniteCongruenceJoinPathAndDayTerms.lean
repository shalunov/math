import IUPrinted15121ActualFourTermFunctionModelDayModularRectangle
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Insert

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

namespace Congruence
variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

abbrev JoinPath (c d : Congruence σ A) : A → A → Prop :=
  Relation.ReflTransGen (fun x y => c.Rel x y ∨ d.Rel x y)

private theorem coordinate_step (c d : Congruence σ A) (o : σ.Op)
    (e : Fin (σ.arity o) → A) (i : Fin (σ.arity o)) {a b : A} (h : JoinPath c d a b) :
    JoinPath c d (AlgebraOf.eval o (Function.update e i a))
      (AlgebraOf.eval o (Function.update e i b)) := by
  classical
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    refine ih.tail ?_
    rcases hxy with hc | hd
    · apply Or.inl
      apply c.compatible
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact hc
      · simp only [Function.update_of_ne hj]
        exact c.refl _
    · apply Or.inr
      apply d.compatible
      intro j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self]
        exact hd
      · simp only [Function.update_of_ne hj]
        exact d.refl _

private theorem compatiblePath (c d : Congruence σ A) (o : σ.Op)
    (f g : Fin (σ.arity o) → A) (h : ∀ i, JoinPath c d (f i) (g i)) :
    JoinPath c d (AlgebraOf.eval o f) (AlgebraOf.eval o g) := by
  classical
  let mix (s : Finset (Fin (σ.arity o))) (i : Fin (σ.arity o)) := if i ∈ s then g i else f i
  have walk (s : Finset (Fin (σ.arity o))) :
      JoinPath c d (AlgebraOf.eval o f) (AlgebraOf.eval o (mix s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : mix ∅ = f := funext (fun i => by simp [mix])
      rw [h0]
    | insert i s hi ih =>
      have hold : Function.update (mix s) i (f i) = mix s := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mix,hi]
        · exact Function.update_of_ne hj _ _
      have hnew : Function.update (mix s) i (g i) = mix (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [mix]
        · simp [mix,hj,Function.update_of_ne hj,Finset.mem_insert]
      exact ih.trans (hold ▸ hnew ▸ coordinate_step c d o (mix s) i (h i))
  have hAll : mix Finset.univ = g := funext (fun i => by simp [mix])
  exact hAll ▸ walk Finset.univ

private def joinPathCongruence (c d : Congruence σ A) : Congruence σ A where
  Rel := JoinPath c d
  refl _ := Relation.ReflTransGen.refl
  symm h := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih =>
      rcases hxy with hc | hd
      · exact ih.head (Or.inl (c.symm hc))
      · exact ih.head (Or.inr (d.symm hd))
  trans h k := h.trans k
  compatible := compatiblePath c d

/-- The actual lattice join is exactly a finite path of the two
given congruences, not a replacement relation with compatibility
left as a premise. -/
theorem sup_rel_iff_actual_join_path (c d : Congruence σ A) {a b : A} :
    (c ⊔ d).Rel a b ↔ JoinPath c d a b := by
  constructor
  · have h1 : c ≤ joinPathCongruence c d := fun _ _ h =>
      Relation.ReflTransGen.single (Or.inl h)
    have h2 : d ≤ joinPathCongruence c d := fun _ _ h =>
      Relation.ReflTransGen.single (Or.inr h)
    exact fun e => (sup_le h1 h2) e
  · intro h
    have hc : c ≤ c ⊔ d := le_sup_left
    have hd : d ≤ c ⊔ d := le_sup_right
    induction h with
    | refl => exact (c ⊔ d).refl _
    | tail _ he ih => exact (c ⊔ d).trans ih (he.elim (fun e => hc e) (fun e => hd e))

end Congruence

namespace ActualFourTermFunction
variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

theorem actual_day_path {T : Set (Equation σ)} (hA : ModelsEquations T A)
    (hT : EquationsCongruenceModular T A) :
    Congruence.JoinPath (dayAlpha (σ := σ) (A := A) ⊓ dayBeta) dayGamma (var 0) (var 3) :=
  (Congruence.sup_rel_iff_actual_join_path _ _).1 (day_modular_rectangle hA hT)

end ActualFourTermFunction
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.Congruence.sup_rel_iff_actual_join_path
#print axioms InvariantsUniversality.ResidualDetector.ActualFourTermFunction.actual_day_path
