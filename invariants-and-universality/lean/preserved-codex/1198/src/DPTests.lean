import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Real.Cardinality

/-! §11.9.8. Continuous tests for both cardinal bounds. -/
open TopologicalSpace MeasureTheory Set Function Filter Cardinal Topology
open scoped ENNReal Cardinal

namespace DP45

variable {H : Type} [TopologicalSpace H] [CompactSpace H] {B : Set (Set H)}

/-- Code a continuous test by finite basic covers of its rational closed sublevels.
The open level giving the outer approximation is recorded by a second rational. -/
theorem continuous_tests_le (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠) :
    #C(H, ℝ) ≤ 𝔠 := by
  classical
  let J := {p : ℚ × ℚ // p.1 < p.2}
  have enc (f : C(H, ℝ)) (p : J) :
      ∃ s : Finset B, ∀ x : H, (f x ≤ (p.1.1 : ℝ) → ∃ u ∈ s, x ∈ u.1) ∧
        ((∃ u ∈ s, x ∈ u.1) → f x < (p.1.2 : ℝ)) := by
    let K := f ⁻¹' Iic (p.1.1 : ℝ)
    let U := f ⁻¹' Iio (p.1.2 : ℝ)
    let V := {u : B // u.1 ⊆ U}
    have hK : IsCompact K := (isClosed_Iic.preimage f.continuous).isCompact
    have hU : IsOpen U := isOpen_Iio.preimage f.continuous
    have hcov : K ⊆ ⋃ v : V, v.1.1 := by
      intro x hx
      have hx' : x ∈ U := lt_of_le_of_lt (show f x ≤ (p.1.1 : ℝ) from hx) (Rat.cast_lt.mpr p.2)
      obtain ⟨u, hu, hxu, huU⟩ := hB.exists_subset_of_mem_open hx' hU
      exact mem_iUnion.mpr ⟨⟨⟨u, hu⟩, huU⟩, hxu⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun v : V => v.1.1)
      (fun v => hB.isOpen v.1.2) hcov
    refine ⟨s.image Subtype.val, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp (hs hx)
      exact ⟨v.1, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hxv⟩
    · rintro ⟨u, hu, hxu⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      exact v.2 hxu
  choose code hcode using enc
  have hinj : Injective code := by
    have le (f g : C(H, ℝ)) (he : code f = code g) (x : H) : g x ≤ f x := by
      by_contra! h
      obtain ⟨r, hfr, hrg⟩ := exists_rat_btwn h
      obtain ⟨s, hrs, hsg⟩ := exists_rat_btwn hrg
      let p : J := ⟨(r, s), Rat.cast_lt.mp hrs⟩
      have hmem := (hcode f p x).1 hfr.le
      rw [he] at hmem
      exact (not_lt_of_ge hsg.le) ((hcode g p x).2 hmem)
    intro f g he
    exact ContinuousMap.ext fun x => le_antisymm (le g f he.symm x) (le f g he x)
  have hfin : #(Finset B) ≤ 𝔠 := by
    have hB' : #B ≤ #ℝ := hw.trans_eq mk_real.symm
    obtain ⟨e⟩ := hB'
    exact (mk_le_of_injective (Finset.map_injective e)).trans_eq
      ((mk_finset_of_infinite ℝ).trans mk_real)
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_arrow, lift_id, lift_id]
  exact (power_le_power_right hfin).trans
    ((power_le_power_left continuum_ne_zero mk_le_aleph0).trans_eq continuum_power_aleph0)

variable [T2Space H] [MeasurableSpace H] [BorelSpace H]

/-- Every density is a limit of a sequence of continuous tests. -/
theorem l1_densities_le (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠)
    (μ : Measure H) [IsFiniteMeasure μ] [μ.Regular] : #(Lp ℝ 1 μ) ≤ 𝔠 := by
  let T := ContinuousMap.toLp 1 μ ℝ (E := ℝ)
  have hd : DenseRange T := ContinuousMap.toLp_denseRange ℝ μ ℝ ENNReal.one_ne_top
  have approx (x : Lp ℝ 1 μ) : ∃ u : ℕ → C(H, ℝ), Tendsto (T ∘ u) atTop (𝓝 x) := by
    obtain ⟨v, hv, lim⟩ := mem_closure_iff_seq_limit.mp (hd x)
    choose u hu using hv
    refine ⟨u, ?_⟩
    rw [show T ∘ u = v from funext hu]
    exact lim
  choose u hu using approx
  have hu' : Injective u := by
    intro x y e
    have hx := hu x
    rw [e] at hx
    exact tendsto_nhds_unique hx (hu y)
  refine (mk_le_of_injective hu').trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_nat]
  exact (power_le_power_right (continuous_tests_le hB hw)).trans_eq continuum_power_aleph0

/-- Continuous integrals distinguish all regular probabilities, including on a
nonmetrizable square equipped with its full Borel sigma-algebra. -/
theorem radon_tests_le (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠) :
    #{ν : Measure H // IsProbabilityMeasure ν ∧ ν.Regular} ≤ 2 ^ 𝔠 := by
  let T := fun (ν : {ν : Measure H // IsProbabilityMeasure ν ∧ ν.Regular}) (f : C(H, ℝ)) =>
    ∫ x, f x ∂ν.1
  have hinj : Injective T := by
    intro μ ν e
    have := μ.2.2
    have := ν.2.2
    apply Subtype.ext
    apply Measure.ext_of_integral_eq_on_compactlySupported
    exact fun f => congrFun e f.toContinuousMap
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_arrow, lift_id, lift_id, mk_real]
  refine (power_le_power_left continuum_ne_zero (continuous_tests_le hB hw)).trans_eq ?_
  change (2 ^ ℵ₀) ^ 𝔠 = 2 ^ 𝔠
  rw [← power_mul, aleph0_mul_continuum]

omit [MeasurableSpace H] [BorelSpace H] in
theorem square_radon_tests_le (hB : IsTopologicalBasis B) (hw : #B ≤ 𝔠)
    [MeasurableSpace (H × H)] [BorelSpace (H × H)] :
    #{ν : Measure (H × H) // IsProbabilityMeasure ν ∧ ν.Regular} ≤ 2 ^ 𝔠 :=
  radon_tests_le (hB.prod hB)
    (mk_image2_le.trans ((mul_le_mul' hw hw).trans_eq continuum_mul_self))

#print axioms continuous_tests_le
#print axioms l1_densities_le
#print axioms radon_tests_le
#print axioms square_radon_tests_le
end DP45
