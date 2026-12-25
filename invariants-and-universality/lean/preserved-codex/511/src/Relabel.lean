import Reference
import Codes
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! Independent-Classes.tex, ind:thm:class, lines 93–100. -/

namespace IU.Ch5

/-- A fixed enumeration covers the unchanged remainder and every replacement
block. If there are no selected classes, the remainder is the whole model. -/
theorem Reference.enumeration {M I J : Type} {T : Theory M I} (A : Reference T J)
    (h : A.B.Infinite) : Nonempty (A.Domain ≃ ℕ) := by
  classical
  have := A.count.to_subtype
  have : Countable J := by
    let c : J → A.B := fun j => ⟨A.c j, A.mem j⟩
    have hc : Function.Injective c := by
      intro j k e
      have eq : A.c j = A.c k := congrArg Subtype.val e
      apply A.distinct
      rw [eq]
      exact T.equiv.refl _
    exact hc.countable
  have : Countable A.rest := by
    let r : A.rest → A.B := fun x => ⟨x.val, x.property.1⟩
    have hr : Function.Injective r := fun _ _ e => Subtype.ext (congrArg (fun y : A.B => y.val) e)
    exact hr.countable
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat A.Domain
  refine Function.Embedding.antisymm ⟨g, hg⟩ ?_
  by_cases hj : Nonempty J
  · let j := Classical.choice hj
    exact ⟨fun n => Sum.inr (j, n), fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2⟩
  · have ht (x : A.B) : T.tag x.val = none := by
      by_contra ne
      obtain ⟨j, _⟩ := A.cover _ x.property ne
      exact hj ⟨j⟩
    let r : A.B → A.rest := fun x => ⟨x.val, x.property, ht x⟩
    have hr : Function.Injective r := fun _ _ e => Subtype.ext (congrArg (fun y : A.rest => y.val) e)
    let u := h.natEmbedding
    exact ⟨fun n => Sum.inl (r (u n)), fun _ _ e => u.injective (hr (Sum.inl.inj e))⟩

/-- Relabel a model by pulling its full diagram back along the enumeration.
Each output coordinate is just an input coordinate. -/
theorem renumber {M I U : Type} (T : Theory M I) (e : U ≃ ℕ) :
    ∃ F : Models T U → Models T ℕ, Measurable F ∧
      ∀ x y, Isomorphic (F x) (F y) ↔ Isomorphic x y := by
  let code (x : Models T U) : Code T ℕ := fun n p a => x.val n p (e.symm ∘ a)
  have valid (x : Models T U) : ∃ f : ℕ → M,
      Function.Injective f ∧ Elementary T (Set.range f) ∧ diagram T f = code x := by
    obtain ⟨f, inj, elem, hd⟩ := x.property
    refine ⟨f ∘ e.symm, inj.comp e.symm.injective, ?_, ?_⟩
    · rw [e.symm.surjective.range_comp]
      exact elem
    · unfold code
      rw [← hd]
      rfl
  let F : Models T U → Models T ℕ := fun x => ⟨code x, valid x⟩
  refine ⟨F, ?_, fun x y => ?_⟩
  · have mc : Measurable code := by
      have h : Measurable fun x : Models T U => x.val := measurable_subtype_coe
      exact Measurable.of_eval fun n => Measurable.of_eval fun p => Measurable.of_eval fun a =>
        (measurable_pi_apply (e.symm ∘ a)).comp
          ((measurable_pi_apply p).comp ((measurable_pi_apply n).comp h))
    exact mc.subtype_mk
  · constructor
    · rintro ⟨d, hd⟩
      refine ⟨(e.trans d).trans e.symm, fun n p a => ?_⟩
      simpa [F, code, Function.comp_def] using hd n p (e ∘ a)
    · rintro ⟨d, hd⟩
      refine ⟨(e.symm.trans d).trans e, fun n p a => ?_⟩
      simpa [F, code, Function.comp_def] using hd n p (e.symm ∘ a)

end IU.Ch5

#print axioms IU.Ch5.Reference.enumeration
#print axioms IU.Ch5.renumber
