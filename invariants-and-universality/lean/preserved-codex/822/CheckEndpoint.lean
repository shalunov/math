import IU822Internal
open IU822Internal
universe u

#check IU822Internal.printed_diagonal_evaluation_8_2_2_internal
#print IU822Internal.printed_diagonal_evaluation_8_2_2_internal
#print axioms IU822Internal.printed_diagonal_evaluation_8_2_2_internal
#print axioms IU822Internal.diagonal_evaluation_sentence
#print axioms IU822Internal.diagonal_evaluation_fair_coin
#print axioms IU822Internal.internal_measure_diagonal
#print axioms IU822Internal.internal_category_diagonal
#print axioms IU822Internal.Form.whole_printed_scope

example :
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
          (row A r d ↔ mem r H)) :=
  IU822Internal.printed_diagonal_evaluation_8_2_2_internal

