import SameFilter16411
import Corollary16411

/-!
Boundary-of-Universality.tex, lines 3786–3791 at
6fcbf322f7427c66d562949b1380a8b2cf5c36c9.
The three previously verified native clauses are imported verbatim.
Only the last clause is conditional. Its three outstanding §16.4.10
inputs are the original ones. See metric_inputs_iff for the precise
remaining field of MetricInputs.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
universe u
namespace IU16411
open IU16410 IU.FixedGroupHosts InvariantsUniversality.OmittedGroup.Metric
open scoped Cardinal Ordinal
theorem beyond_metrizable_concrete_conditional :
    (∀ {δ K : Cardinal.{u}}, ℵ₀ ≤ δ → K = 2 ^ δ → K.IsSingular →
      ∀ {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
        [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)], #I ≤ K →
        (∀ i, WeightAtMost (H i) K) → (∀ i, ResiduallyMetrizable (H i)) →
        CommonDiscreteGuest H (Order.succ K.ord.cof)) ∧
    ((Cardinal.continuum : Cardinal.{u}) = ℵ_ (ω_ 1) →
      ¬ HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) ∧
    (GCH.{u} → HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) ∧
      HasNonmetrizableUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) ∧
    ((ConZFC → Consistent (fun V => V.GCH)) →
      (∀ V : ZFCModel.{0}, V.GCH → MetricInputs V) →
      (∀ V : ZFCModel.{0}, CentralOmission V) → ConZFC →
        (∃ E : CohenExtension.{0}, Contrast E ∧ AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension) ∧
        Independent AllSINAtK) :=
  ⟨beyond_metrizable_hosts_16411.1, beyond_metrizable_hosts_16411.2.1,
    beyond_metrizable_hosts_16411.2.2.1, concrete_comparison⟩

end IU16411
