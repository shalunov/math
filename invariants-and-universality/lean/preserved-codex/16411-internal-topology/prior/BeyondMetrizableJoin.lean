import BeyondMetrizableNative
import BeyondMetrizableModels

/-!
Boundary-of-Universality.tex, lines 3786–3791 at
6fcbf322f7427c66d562949b1380a8b2cf5c36c9.

The central assertion and both native implications are free of model
hypotheses. The last conjunct exposes every open producer of the model
comparison, including the four from §16.4.10.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

universe u
namespace IU16411
open IU16410 IU.FixedGroupHosts InvariantsUniversality.OmittedGroup.Metric
open scoped Cardinal Ordinal

theorem beyond_metrizable_hosts_conditional :
    (∀ {δ K : Cardinal.{u}}, ℵ₀ ≤ δ → K = 2 ^ δ → K.IsSingular →
      ∀ {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
        [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)], #I ≤ K →
        (∀ i, WeightAtMost (H i) K) → (∀ i, ResiduallyMetrizable (H i)) →
        CommonDiscreteGuest H (Order.succ K.ord.cof)) ∧
    ((Cardinal.continuum : Cardinal.{u}) = ℵ_ (ω_ 1) →
      ¬ HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) ∧
    (GCH.{u} → HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) ∧
      HasNonmetrizableUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) ∧
    (GCHPreparation → ForcingConstruction →
      (∀ N : ZFCModel.{0}, N.GCH → MetricSources N) →
      (∀ N : ZFCModel.{0}, NegativeSources N) →
      (∀ N : ZFCModel.{0}, Factors N) →
      (∀ N : ZFCModel.{0}, N.GCH → Powers N) →
      ConZFC →
        (∃ E : CohenExtension.{0}, Contrast E ∧ AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension) ∧
        Independent AllSINAtK) :=
  ⟨beyond_metrizable_hosts_native.1, beyond_metrizable_hosts_native.2.1,
    beyond_metrizable_hosts_native.2.2, beyond_metrizable_same_models⟩

end IU16411
