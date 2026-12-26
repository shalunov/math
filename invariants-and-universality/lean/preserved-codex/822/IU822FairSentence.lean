import IU822Internal

/-! Membership-language form of the diagonal assertion with a fair-coin
witness. The law is quantified before the relation. The cone test is shared
by the fair-coin, prescribed-law and category clauses, each of which has
its own oracle and domain. -/
noncomputable section
open FirstOrder FirstOrder.Language
namespace IU822Internal.Form
open SyntaxZF
universe u
variable {M : Type u} [L.Structure M] {α : Type}

def f_relation_domain (A : α) : L.Formula α :=
  every <| fimp (atom v0 (.inl A)) <| someOne <| someOne <|
    fand (f_binary v1) (fand (f_degree v0) (f_orderedPair v2 v1 v0))

def f_diagonal_on (A H c E : α) : L.Formula α :=
  every <| every <| fimp (atom v1 (.inl (.inl E))) <| fimp (f_degree v0) <|
    fimp (f_aboveJoin v0 (.inl (.inl c)) v1) <|
      fiff (f_row (.inl (.inl A)) v1 v0) (atom v1 (.inl (.inl H)))

def f_law_clause (A H μ : α) : L.Formula α :=
  someOne <| someOne <| fand (f_binary v1) <|
    fand (f_conull (.inl (.inl μ)) v0)
      (f_diagonal_on (.inl (.inl A)) (.inl (.inl H)) v1 v0)

def f_category_clause (A H : α) : L.Formula α :=
  someOne <| someOne <| fand (f_binary v1) <|
    fand (f_comeager v0) (f_diagonal_on (.inl (.inl A)) (.inl (.inl H)) v1 v0)

/-- The three innermost variables after choosing the cone test are H, A, μ.
The quantifier over ν shifts A and H one position in its own clause. -/
def f_with_law : L.Sentence :=
  someOne <| fand (f_fairCoin v0) <|
    every <| fimp (f_relation_domain v0) <|
      someOne <| fand (f_coneTest v1 v0) <|
        fand (f_law_clause v1 v0 v2) <|
          fand (every (fimp (f_borelProbability v0) (f_law_clause v2 v1 v0)))
            (f_category_clause v1 v0)

theorem realize_with_law (valuation : Empty → M) :
    Formula.Realize f_with_law valuation ↔
      ∃ μ : M, fairCoin μ ∧
        ∀ A : M, (∀ p, mem p A → ∃ r d, binary r ∧ degree d ∧ orderedPair p r d) →
        ∃ H, coneTest A H ∧
          (∃ c E, binary c ∧ conull μ E ∧
            ∀ r d, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H)) ∧
          (∀ ν : M, borelProbability ν → ∃ c E, binary c ∧ conull ν E ∧
            ∀ r d, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H)) ∧
          (∃ c E, binary c ∧ comeager E ∧
            ∀ r d, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H)) := by
  simp only [f_with_law, f_relation_domain, f_law_clause, f_category_clause,
    f_diagonal_on, someOne_iff, every_iff, fand, Formula.realize_inf, fimp,
    Formula.realize_imp, fiff, Formula.realize_iff, atom_iff, realize_fairCoin,
    realize_binary, realize_degree, realize_orderedPair, realize_coneTest,
    realize_borelProbability, realize_conull, realize_comeager, realize_aboveJoin,
    realize_row, v2, v1, v0, Sum.elim_inl, Sum.elim_inr]

theorem with_law_scope :
    (∀ (M : Type u) [Nonempty M] [L.Structure M], M ⊨ zf → internalAD M →
      ∃ μ : M, fairCoin μ ∧
        ∀ A : M, (∀ p, mem p A → ∃ r d, binary r ∧ degree d ∧ orderedPair p r d) →
        ∃ H, coneTest A H ∧
          (∃ c E, binary c ∧ conull μ E ∧
            ∀ r d, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H)) ∧
          (∀ ν : M, borelProbability ν → ∃ c E, binary c ∧ conull ν E ∧
            ∀ r d, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H)) ∧
          (∃ c E, binary c ∧ comeager E ∧
            ∀ r d, mem r E → degree d → aboveJoin d c r → (row A r d ↔ mem r H))) ↔
    ∀ (N : Type u) [Nonempty N] [L.Structure N], N ⊨ zf → N ⊨ f_ad → N ⊨ f_with_law := by
  constructor
  · intro hh N _ _ hz ha
    exact (realize_with_law (M := N) default).mpr (hh N hz (ad_iff.mp ha))
  · intro hh N _ _ hz ha
    exact (realize_with_law (M := N) default).mp (hh N hz (ad_iff.mpr ha))

end IU822Internal.Form
end
