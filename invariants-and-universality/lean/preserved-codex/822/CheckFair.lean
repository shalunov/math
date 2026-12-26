import IU822FairWhole
open FirstOrder FirstOrder.Language IU822Internal IU822Internal.DiagProb
universe u

#print IU822Internal.zf_ad_fairCoin_exists
#print IU822Internal.printed_diagonal_evaluation_8_2_2_internal_with_fair_coin
#print IU822Internal.printed_diagonal_evaluation_8_2_2_sentence_with_fair_coin
#print IU822Internal.Form.f_with_law
#check IU822Internal.Form.realize_with_law
#check IU822Internal.Form.with_law_scope
#print axioms IU822Internal.zf_ad_fairCoin_exists
#print axioms IU822Internal.printed_diagonal_evaluation_8_2_2_internal_with_fair_coin
#print axioms IU822Internal.printed_diagonal_evaluation_8_2_2_sentence_with_fair_coin
#print axioms IU822Internal.Form.realize_with_law
#print axioms IU822Internal.Form.with_law_scope
#print axioms IU822Internal.Fair.mass_cylinder
#print axioms IU822Internal.Fair.mass.add_union
#print axioms IU822Internal.Fair.regular_borel
#print axioms IU822Internal.Fair.FiniteContent.split
#print axioms IU822Internal.Fair.FiniteContent.limit
#print axioms IU822Internal.Fair.coin_graph
#print axioms IU822Internal.Fair.graph_series

example {M : Type u} [Nonempty M] [L.Structure M]
    (h : M ⊨ zf) (had : internalAD M) :
    ∃ μ : M, borelProbability μ ∧
    ∀ r n : M, binary r → nat n →
      ∃ A v o one k : M, cylinder A r n ∧ app μ A v ∧ zero o ∧ succ o one ∧
        twoPower n k ∧ rationalValue v one k :=
  zf_ad_fairCoin_exists h had

example :
    ∀ (M : Type u) [Nonempty M] [L.Structure M], FirstOrder.Language.Theory.Model M zf →
    (∀ P : M, (∀ z : M, mem z P → baire z) →
      ∃ s : M, strategy s ∧
        ((∀ z : M, baire z → followsI z s → mem z P) ∨
         (∀ z : M, baire z → followsII z s → ¬ mem z P))) →
      ∃ μ : M, fairCoin μ ∧
        ∀ A : M, (∀ p, mem p A → ∃ r d, binary r ∧ degree d ∧ orderedPair p r d) →
        ∃ H, (∀ r, mem r H ↔
          binary r ∧ ∃ b, binary b ∧ ∀ d, degree d → above d b → row A r d) ∧
          (∃ c E, binary c ∧ conull μ E ∧
            ∀ r d, mem r E → degree d → (∃ j, interleave j c r ∧ above d j) → (row A r d ↔ mem r H)) ∧
          (∀ ν : M, borelProbability ν → ∃ c E, binary c ∧ conull ν E ∧
            ∀ r d, mem r E → degree d → (∃ j, interleave j c r ∧ above d j) → (row A r d ↔ mem r H)) ∧
          (∃ c E, binary c ∧ comeager E ∧
            ∀ r d, mem r E → degree d → (∃ j, interleave j c r ∧ above d j) → (row A r d ↔ mem r H)) :=
  IU822Internal.printed_diagonal_evaluation_8_2_2_internal_with_fair_coin

example :
    ∀ (N : Type u) [Nonempty N] [L.Structure N],
      N ⊨ zf → N ⊨ Form.f_ad → N ⊨ Form.f_with_law :=
  IU822Internal.printed_diagonal_evaluation_8_2_2_sentence_with_fair_coin

