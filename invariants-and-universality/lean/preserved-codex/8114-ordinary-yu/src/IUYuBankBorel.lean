import IU864RawRelativeOn871

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function MeasureTheory ClosedLocalRead
open scoped Classical

theorem exprTotal_borel (c : Expr) : MeasurableSet {p | ExprTotal c p} := by
  rw [show {p | ExprTotal c p} =
    ⋂ i : ℕ, ⋃ a : ℕ, {p | Evaluates p c i a} by ext p; simp [ExprTotal]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun a => evaluates_borel c i a

theorem exprOutput_spec (c : Expr) (p : Baire) (i a : ℕ) :
    exprOutput c p i=a ↔ Evaluates p c i a ∨ (¬ ∃ b, Evaluates p c i b) ∧ a=0 := by
  by_cases h : ∃ b, Evaluates p c i b
  · obtain ⟨b,hb⟩ := h
    rw [exprOutput_of_evaluates hb]
    constructor
    · rintro rfl
      exact Or.inl hb
    · rintro (ha | ⟨hn,_⟩)
      · exact evaluates_unique hb ha
      · exact False.elim (hn ⟨b,hb⟩)
  · rw [exprOutput,dite_eq_right h]
    constructor
    · exact fun hg => Or.inr ⟨h,hg.symm⟩
    · rintro (ha | ⟨_,hh⟩)
      · exact False.elim (h ⟨a,ha⟩)
      · exact hh.symm

theorem exprOutput_borel (c : Expr) (i : ℕ) : Measurable (fun p => exprOutput c p i) := by
  apply measurable_to_countable'
  intro a
  change MeasurableSet {p | exprOutput c p i=a}
  rw [show {p | exprOutput c p i=a} =
    {p | Evaluates p c i a} ∪ ((⋃ b : ℕ, {p | Evaluates p c i b})ᶜ ∩ { _p : Baire | a=0}) by
      ext p; simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion]; exact exprOutput_spec c p i a]
  exact (evaluates_borel c i a).union
    ((MeasurableSet.iUnion fun b => evaluates_borel c i b).compl.inter (MeasurableSet.const _))

theorem expressionBank_borel (fallback : Baire) (n : ℕ) : Measurable (expressionBank fallback n) :=
  Measurable.ite (exprTotal_borel _) (measurable_pi_iff.mpr (exprOutput_borel _)) measurable_const

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
