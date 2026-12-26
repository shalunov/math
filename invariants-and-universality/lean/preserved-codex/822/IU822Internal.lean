import IU822Category
import IU822Law
import IU822Sentences

/-!
Invariants and Universality, Chapter 8, Lemma 8.2.2, inv:l:diag
including inv:eq:degree-1. The same internal H is used throughout.
Each prescribed law receives its own real and domain. The category
argument has its own real and domain as well.
-/
namespace IU822Internal
universe u

theorem printed_diagonal_evaluation_8_2_2_internal :
  ∀ (M : Type u) [Nonempty M] [L.Structure M],
  FirstOrder.Language.Theory.Model M zf →
  (∀ P : M, (∀ z : M, mem z P → baire z) →
    ∃ s : M, strategy s ∧
      ((∀ z : M, baire z → followsI z s → mem z P) ∨
       (∀ z : M, baire z → followsII z s → ¬ mem z P))) →
  ∀ A : M, (∀ p : M, mem p A →
    ∃ r d : M, binary r ∧ degree d ∧ orderedPair p r d) →
    ∃ H : M,
      (∀ r : M, mem r H ↔
        binary r ∧ ∃ b : M, binary b ∧
          ∀ d : M, degree d → above d b → row A r d) ∧
      (∀ μ : M, borelProbability μ →
        ∃ c E : M, binary c ∧ conull μ E ∧
          ∀ r d : M, mem r E → degree d → aboveJoin d c r →
            (row A r d ↔ mem r H)) ∧
      (∃ c E : M, binary c ∧ comeager E ∧
        ∀ r d : M, mem r E → degree d → aboveJoin d c r →
          (row A r d ↔ mem r H)) := by
  intro M _ _ h had A _
  obtain ⟨H,ht,_⟩ := zf_coneTest h A
  exact ⟨H,ht,fun _ hm => internal_measure_diagonal h had ht hm,
    internal_category_diagonal h had ht⟩

open FirstOrder FirstOrder.Language

/-- Semantic entailment of the actual membership-language sentence. -/
theorem diagonal_evaluation_sentence :
    ∀ (N : Type u) [Nonempty N] [L.Structure N],
    N ⊨ zf → N ⊨ Form.f_ad → N ⊨ Form.f_diag :=
  Form.whole_printed_scope.mp printed_diagonal_evaluation_8_2_2_internal

/-- In particular, any internal fair-coin law, with its cylinder masses,
uses the very same cone test. -/
theorem diagonal_evaluation_fair_coin
    {M : Type u} [Nonempty M] [L.Structure M] (h : M ⊨ zf) (had : internalAD M)
    {A : M} (ha : ∀ p, mem p A → ∃ r d, binary r ∧ degree d ∧ orderedPair p r d)
    {μ : M} (hm : fairCoin μ) :
    ∃ H, coneTest A H ∧
      ∃ c E, binary c ∧ conull μ E ∧ ∀ r d, mem r E → degree d → aboveJoin d c r →
        (row A r d ↔ mem r H) := by
  obtain ⟨H,ht,hmeasure,_⟩ := printed_diagonal_evaluation_8_2_2_internal M h had A ha
  exact ⟨H,ht,hmeasure μ (fairCoin_borelProbability hm)⟩

end IU822Internal
