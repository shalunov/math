import BeyondMetrizableHostsExact
import NativePositive

/-!
# Corollary 16.4.11, the two native implications

The §16.4.10 host has the same invariant neighborhoods, weight predicates
and embeddings. Swap the order of the two topological typeclass arguments.
The published §16.4.11 diagonal proof then applies without a host hypothesis.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

universe u
namespace InvariantsUniversality.OmittedGroup.Metric
open IU.FixedGroupHosts
open scoped Cardinal Ordinal

theorem fixedK_metrizable_input (h : GCH.{u}) :
    HasUniversalMetrizableSIN (ℵ_ (ω_ 1) : Cardinal.{u}) := by
  obtain ⟨H, g, t, hm, ht, hs, hw, hu⟩ := fixedK_metrizableSIN_positive.{u} h
  let _ := g
  let _ := t
  refine ⟨H, g, t, ht, hm, hs, hw, ?_⟩
  intro G gG tG tgG metG sinG wG
  exact hu G sinG wG

/-- The power of the actual §16.4.10 host receives every Hausdorff SIN guest
of weight at most ℵ_(ω₁), with its original topology. -/
theorem fixedK_universal_SIN_of_GCH (h : GCH.{u}) :
    HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) ∧
      HasNonmetrizableUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) :=
  gch_universal_SIN_of_metrizable fixedK_metrizable_input h

/-- Native comparison. The GCH and continuum premises belong to separate
implications. This statement does not assert existence of either model. -/
theorem beyond_metrizable_hosts_native :
    (∀ {δ K : Cardinal.{u}}, ℵ₀ ≤ δ → K = 2 ^ δ → K.IsSingular →
      ∀ {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
        [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)], #I ≤ K →
        (∀ i, WeightAtMost (H i) K) → (∀ i, ResiduallyMetrizable (H i)) →
        CommonDiscreteGuest H (Order.succ K.ord.cof)) ∧
    ((Cardinal.continuum : Cardinal.{u}) = ℵ_ (ω_ 1) →
      ¬ HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) ∧
    (GCH.{u} → HasUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u}) ∧
      HasNonmetrizableUniversalSIN (ℵ_ (ω_ 1) : Cardinal.{u})) :=
  ⟨beyond_metrizable_hosts.1, beyond_metrizable_hosts.2.1, fixedK_universal_SIN_of_GCH⟩

end InvariantsUniversality.OmittedGroup.Metric
