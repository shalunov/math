import IU822ZF
import IU822Games
import IU822Probability
import IU822Degree

namespace IU822Internal
universe u

/-- The statement of Lemma 8.2.2, including the definition of H. -/
def diagonalStatement : Prop :=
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
          (row A r d ↔ mem r H))

#print diagonalStatement
#print axioms diagonalStatement
end IU822Internal
