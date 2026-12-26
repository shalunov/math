import IU822FairExistence
import IU822FairSentence

/-!
Invariants and Universality, Lemma 8.2.2, inv:l:diag and inv:eq:degree-1.
One internal fair probability is exhibited before choosing A. For each A,
all three clauses have the same cone test and independent witnesses.
-/
namespace IU822Internal
open FirstOrder FirstOrder.Language
universe u

theorem printed_diagonal_evaluation_8_2_2_internal_with_fair_coin :
    ∀ (M : Type u) [Nonempty M] [L.Structure M], M ⊨ zf → internalAD M →
      ∃ μ : M, fairCoin μ ∧
        ∀ A : M, (∀ p, mem p A → ∃ r d, binary r ∧ degree d ∧ orderedPair p r d) →
        ∃ H, coneTest A H ∧
          (∃ c E, binary c ∧ conull μ E ∧
            ∀ r d, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H)) ∧
          (∀ ν : M, borelProbability ν → ∃ c E, binary c ∧ conull ν E ∧
            ∀ r d, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H)) ∧
          (∃ c E, binary c ∧ comeager E ∧
            ∀ r d, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H)) := by
  intro M _ _ h had
  obtain ⟨μ,hm⟩ := zf_ad_fairCoin_exists h had
  refine ⟨μ,hm,?_⟩
  intro A ha
  obtain ⟨H,ht,hprob,hcat⟩ := printed_diagonal_evaluation_8_2_2_internal M h had A ha
  exact ⟨H,ht,hprob μ hm.1,hprob,hcat⟩

theorem printed_diagonal_evaluation_8_2_2_sentence_with_fair_coin :
    ∀ (M : Type u) [Nonempty M] [L.Structure M],
      M ⊨ zf → M ⊨ Form.f_ad → M ⊨ Form.f_with_law :=
  Form.with_law_scope.mp printed_diagonal_evaluation_8_2_2_internal_with_fair_coin

end IU822Internal
