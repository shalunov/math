import Pseudometric16411

/-! The two internal topology producers needed by the checked §16.4.11 receiver. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU16411
open IU16410
universe u

theorem internal_topology :
    (∀ M : ZFCModel.{u}, Factors M) ∧
    (∀ M : ZFCModel.{u}, M.GCH → Powers M) :=
  ⟨Top.factors,Top.powers⟩

/-- Specialization of the original comparison to its four owner inputs. -/
theorem internal_comparison
    (prepare : GCHPreparation)
    (force : ForcingConstruction)
    (metrics : ∀ N : ZFCModel.{0}, N.GCH → MetricSources N)
    (negative : ∀ N : ZFCModel.{0}, NegativeSources N)
    (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E ∧ AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension) ∧
    Independent AllSINAtK :=
  beyond_metrizable_same_models prepare force metrics negative
    internal_topology.1 internal_topology.2 h

end IU16411
