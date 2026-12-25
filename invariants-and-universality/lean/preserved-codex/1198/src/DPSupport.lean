import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Topology.Metrizable.Basic

/-!
# Dales–Plebanek, §11.9.8, first paragraph

Counting compact metrizable supports by the closures of countable subsets
and finite laws on each such support by a countable generating algebra.
-/

open Cardinal MeasureTheory MeasurableSpace TopologicalSpace Set

namespace DP45

/-- On a compact metrizable support, the values on a countable algebra
determine any finite measure, including its total mass. -/
theorem mk_finite_on_compact_metrizable (S : Type) [TopologicalSpace S]
    [CompactSpace S] [MetrizableSpace S] [MeasurableSpace S] [BorelSpace S] :
    #{μ : Measure S // IsFiniteMeasure μ} ≤ 𝔠 := by
  let A := generateSetAlgebra (countableGeneratingSet S)
  have hc : A.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hA : IsSetAlgebra A := isSetAlgebra_generateSetAlgebra
  have hg : ‹MeasurableSpace S› = MeasurableSpace.generateFrom A := by
    unfold A
    rw [generateFrom_generateSetAlgebra_eq,
      generateFrom_countableGeneratingSet]
  let code : {μ : Measure S // IsFiniteMeasure μ} → (A → ℝ) :=
    fun μ a => (μ.val a.val).toReal
  have hi : Function.Injective code := by
    intro μ ν he
    have : IsFiniteMeasure μ.val := μ.property
    have : IsFiniteMeasure ν.val := ν.property
    have heq : ∀ s ∈ A, μ.val s = ν.val s := fun s hs =>
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (congrFun he ⟨s, hs⟩)
    exact Subtype.ext (ext_of_generate_finite A hg (fun _ hs _ ht _ => hA.inter_mem hs ht)
      heq (heq univ hA.univ_mem))
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_real]
  exact (power_le_power_left continuum_ne_zero
    (le_aleph0_iff_set_countable.mpr hc)).trans_eq continuum_power_aleph0

variable {H : Type} [TopologicalSpace H] [T2Space H]

/-- Each compact metrizable subset of H is the closure of a countable
subset of H. The `none` entries also allow the empty support. -/
theorem mk_compact_metrizable_subsets_le (hH : #H = 𝔠) :
    #{s : Set H // IsCompact s ∧ MetrizableSpace s} ≤ 𝔠 := by
  let decode : (ℕ → Option H) → Set H := fun f => closure (some ⁻¹' range f)
  have codes : ∀ s : {s : Set H // IsCompact s ∧ MetrizableSpace s},
      ∃ f : ℕ → Option H, decode f = s.val := by
    intro s
    have : CompactSpace s.val := isCompact_iff_compactSpace.mp s.property.1
    have : MetrizableSpace s.val := s.property.2
    obtain ⟨t, ht, hts, hst⟩ := TopologicalSpace.exists_countable_dense_subset s.val
    obtain ⟨f, hf⟩ := ((ht.image some).insert none).exists_eq_range (by simp)
    refine ⟨f, ?_⟩
    have hpre : some ⁻¹' range f = t := by
      rw [← hf]
      ext x
      simp
    exact (congrArg closure hpre).trans (Subset.antisymm
      (closure_minimal hts s.property.1.isClosed) hst)
  choose f hf using codes
  have hi : Function.Injective f := fun s t h =>
    Subtype.ext ((hf s).symm.trans ((congrArg decode h).trans (hf t)))
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_option, hH, add_one_eq aleph0_le_continuum,
    mk_nat, continuum_power_aleph0]

variable [MeasurableSpace H] [BorelSpace H]

/-- At most continuum many finite measures are carried by compact
metrizable subsets of H. The chosen subset need not be minimal. -/
theorem mk_finite_compact_metrizable_le (hH : #H = 𝔠) :
    #{μ : Measure H // IsFiniteMeasure μ ∧
      ∃ s : Set H, IsCompact s ∧ MetrizableSpace s ∧ μ sᶜ = 0} ≤ 𝔠 := by
  let K := {s : Set H // IsCompact s ∧ MetrizableSpace s}
  let M := {μ : Measure H // IsFiniteMeasure μ ∧
      ∃ s : Set H, IsCompact s ∧ MetrizableSpace s ∧ μ sᶜ = 0}
  have carried : ∀ μ : M, ∃ s : K, μ.val s.valᶜ = 0 := by
    intro μ
    obtain ⟨s, hsc, hsm, hs⟩ := μ.property.2
    exact ⟨⟨s, hsc, hsm⟩, hs⟩
  choose k hk using carried
  suffices hf : ∀ s : K, #(k ⁻¹' {s}) ≤ 𝔠 from
    (mk_le_mk_mul_of_mk_preimage_le k hf).trans
      ((mul_le_mul_left (mk_compact_metrizable_subsets_le hH) _).trans_eq continuum_mul_self)
  intro s
  have : CompactSpace s.val := isCompact_iff_compactSpace.mp s.property.1
  have : MetrizableSpace s.val := s.property.2
  let incl : s.val → H := Subtype.val
  let pull : (k ⁻¹' {s}) → {μ : Measure s.val // IsFiniteMeasure μ} := fun μ =>
    have : IsFiniteMeasure μ.val.val := μ.val.property.1
    ⟨μ.val.val.comap incl, inferInstance⟩
  have recov (μ : (k ⁻¹' {s})) : (pull μ).val.map incl = μ.val.val := by
    have hm : k μ.val = s := μ.property
    have hs : μ.val.val s.valᶜ = 0 := by simpa only [hm] using hk μ.val
    exact (map_comap_subtype_coe s.property.1.isClosed.measurableSet μ.val.val).trans
      (Measure.restrict_eq_self_of_ae_mem hs)
  have hi : Function.Injective pull := by
    intro μ ν he
    apply Subtype.ext
    apply Subtype.ext
    rw [← recov μ, ← recov ν, he]
  exact (mk_le_of_injective hi).trans (mk_finite_on_compact_metrizable s.val)

/-- The support-counting bound for finite Radon measures. -/
theorem mk_regular_metrizable_support_le [CompactSpace H] (hH : #H = 𝔠) :
    #{μ : Measure H // IsFiniteMeasure μ ∧ μ.Regular ∧ MetrizableSpace μ.support} ≤ 𝔠 := by
  refine le_trans ?_ (mk_finite_compact_metrizable_le hH)
  apply mk_le_mk_of_subset
  intro μ hμ
  have : μ.Regular := hμ.2.1
  exact ⟨hμ.1, μ.support, μ.isClosed_support.isCompact, hμ.2.2,
    μ.measure_compl_support_of_regular⟩

#print axioms mk_finite_on_compact_metrizable
#print axioms mk_compact_metrizable_subsets_le
#print axioms mk_finite_compact_metrizable_le
#print axioms mk_regular_metrizable_support_le

end DP45
