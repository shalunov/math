import IU822Semantics

noncomputable section
open FirstOrder FirstOrder.Language
namespace IU822Internal.Form
open SyntaxZF
universe u
variable {M : Type u} [L.Structure M]

def f_ad  : L.Sentence :=
  every (fimp (every (fimp (atom (.inr ()) (.inl (.inr ()))) (f_baire (.inr ())))) (someOne (fand (f_strategy (.inr ())) (forr (every (fimp (f_baire (.inr ())) (fimp (f_followsI (.inr ()) (.inl (.inr ()))) (atom (.inr ()) (.inl (.inl (.inr ()))))))) (every (fimp (f_baire (.inr ())) (fimp (f_followsII (.inr ()) (.inl (.inr ()))) (fnot (atom (.inr ()) (.inl (.inl (.inr ()))))))))))))

theorem realize_ad  (valuation : Empty → M) :
    Formula.Realize (f_ad ) valuation ↔ internalAD M := by
  simp only [f_ad, every_iff, fimp, Formula.realize_imp, atom_iff, realize_baire, someOne_iff, fand, Formula.realize_inf, realize_strategy, forr, Formula.realize_sup, realize_followsI, realize_followsII, fnot, Formula.realize_not, Sum.elim_inl, Sum.elim_inr, internalAD]

def f_diag  : L.Sentence :=
  every (fimp (every (fimp (atom (.inr ()) (.inl (.inr ()))) (someOne (someOne (fand (f_binary (.inl (.inr ()))) (fand (f_degree (.inr ())) (f_orderedPair (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())))))))) (someOne (fand (f_coneTest (.inl (.inr ())) (.inr ())) (fand (every (fimp (f_borelProbability (.inr ())) (someOne (someOne (fand (f_binary (.inl (.inr ()))) (fand (f_conull (.inl (.inl (.inr ()))) (.inr ())) (every (every (fimp (atom (.inl (.inr ())) (.inl (.inl (.inr ())))) (fimp (f_degree (.inr ())) (fimp (f_aboveJoin (.inr ()) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (fiff (f_row (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inr ())) (.inr ())) (atom (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inr ()))))))))))))))))))) (someOne (someOne (fand (f_binary (.inl (.inr ()))) (fand (f_comeager (.inr ())) (every (every (fimp (atom (.inl (.inr ())) (.inl (.inl (.inr ())))) (fimp (f_degree (.inr ())) (fimp (f_aboveJoin (.inr ()) (.inl (.inl (.inl (.inr ())))) (.inl (.inr ()))) (fiff (f_row (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inr ())) (.inr ())) (atom (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inr ()))))))))))))))))))))

theorem realize_diag  (valuation : Empty → M) :
    Formula.Realize (f_diag ) valuation ↔ (∀ A : M, (∀ p, mem p A → ∃ r d, binary r ∧ degree d ∧ orderedPair p r d) →
    ∃ H, coneTest A H ∧
      (∀ μ : M, borelProbability μ →
        ∃ c E, binary c ∧ conull μ E ∧
          ∀ r d, mem r E → degree d → aboveJoin d c r →
            (row A r d ↔ mem r H)) ∧
      (∃ c E, binary c ∧ comeager E ∧
        ∀ r d, mem r E → degree d → aboveJoin d c r →
          (row A r d ↔ mem r H))) := by
  simp only [f_diag, every_iff, fimp, Formula.realize_imp, atom_iff, someOne_iff, fand, Formula.realize_inf, realize_binary, realize_degree, realize_orderedPair, realize_coneTest, realize_borelProbability, realize_conull, realize_aboveJoin, fiff, Formula.realize_iff, realize_row, realize_comeager, Sum.elim_inl, Sum.elim_inr]


theorem ad_iff : M ⊨ f_ad ↔ internalAD M :=
  realize_ad (M := M) default

theorem whole_printed_scope :
    diagonalStatement.{u} ↔
      ∀ (N : Type u) [Nonempty N] [L.Structure N], N ⊨ zf → N ⊨ f_ad → N ⊨ f_diag := by
  constructor
  · intro hh N _ _ hz ha
    exact (realize_diag (M := N) default).mpr (hh N hz (ad_iff.mp ha))
  · intro hh N _ _ hz ha
    exact (realize_diag (M := N) default).mp (hh N hz (ad_iff.mpr ha))

end IU822Internal.Form
