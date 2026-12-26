import IUPrintedIdealChoice9101
import DJKEmbedding
import Mathlib.Analysis.PSeries

open InvariantsUniversality

namespace IU482

open Set Filter MarkedFreeze MarkedFreeze.IdealChoice
open scoped Topology

private noncomputable def weight (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

private theorem weight_nonneg (i : ℕ) : 0 ≤ weight i := by
  unfold weight
  positivity

/-- Extended harmonic mass, allowing divergent sets to have infinite mass. -/
private noncomputable def harmonic : Submeasure.RawSubmeasure where
  mass s := ∑' i, s.indicator (ENNReal.ofReal ∘ weight) i
  empty := by simp
  mono := by
    intro s t h
    exact ENNReal.tsum_le_tsum (indicator_le_indicator_of_subset h fun _ => bot_le)
  subadd := by
    intro s t
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← indicator_union_add_inter_apply]
    exact le_add_of_nonneg_right bot_le
  lower := by
    intro s c h
    apply ENNReal.tsum_le_of_sum_range_le
    intro n
    rw [sum_eq_tsum_indicator, Finset.coe_range, indicator_indicator, inter_comm]
    exact h n

private theorem mass_singleton (i : ℕ) : harmonic.mass {i} = ENNReal.ofReal (weight i) := by
  simp [harmonic, indicator_singleton, tsum_pi_single]

/-- A single finite tail suffices for summability. Conversely, summability
makes the mass outside the increasing finite initial segments tend to zero. -/
private theorem exh_iff (s : Set ℕ) : harmonic.Exh s ↔ Summable (s.indicator weight) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 1 one_pos
    have htail := ENNReal.summable_toReal (lt_trans hn ENNReal.ofReal_lt_top).ne
    apply htail.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop n] with i hi
    by_cases hsi : i ∈ s <;> simp [hi, hsi, ENNReal.toReal_ofReal (weight_nonneg i)]
  · intro hs ε hε
    have hfin : (∑' i, s.indicator (ENNReal.ofReal ∘ weight) i) ≠ ⊤ := by
      rw [indicator_comp_of_zero ENNReal.ofReal_zero]
      exact hs.tsum_ofReal_ne_top
    have ht := (ENNReal.tendsto_tsum_compl_atTop_zero hfin).comp tendsto_finset_range
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
    refine ⟨n, ?_⟩
    change (∑' i : ↥(↑(Finset.range n) : Set ℕ)ᶜ, s.indicator (ENNReal.ofReal ∘ weight) i) <
      ENNReal.ofReal ε at hn
    rw [tsum_subtype, Finset.coe_range, compl_Iio, indicator_indicator, inter_comm] at hn
    exact hn

private theorem proper : ¬ harmonic.Exh univ := by
  rw [exh_iff, indicator_univ]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg weight_nonneg).mpr
    Real.tendsto_sum_range_one_div_nat_succ_atTop

private theorem costs : CostsVanishOn harmonic univ := by
  intro k
  have ht : Tendsto weight atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos := Solecki.dyadic_pos k
  obtain ⟨n, hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hpos))
  refine (finite_lt_nat n).subset ?_
  intro i hi
  have hlarge : ENNReal.ofReal (Solecki.dyadic k) ≤ harmonic.mass {i} := hi.2
  rw [mass_singleton] at hlarge
  exact lt_of_not_ge fun hni =>
    (not_le.mpr ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr (hn i hni))) hlarge

end IU482

open IU482 MarkedFreeze.IdealChoice Set

theorem harmonic_not_essentially_hyperfinite
    (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (R : Setoid Y) (hR : DJK.Hyperfinite R) :
    ¬ MarkedFreeze.BorelRed
      (fun x y : JPCube.Cantor =>
        Summable (fun n : ℕ =>
          if x n = y n then (0 : ℝ) else 1 / ((n : ℝ) + 1)))
      R.r := by
  rintro ⟨f, hf, hred⟩
  -- The finite Borel stages supply a countable Borel target directly.
  have hEC : EssentiallyCountable.{0,0} (idealE harmonic) := by
    obtain ⟨F, _, hB, hfin, hcover⟩ := hR
    refine ⟨Y, inferInstance, inferInstance, R, ?_, ?_, f, hf, ?_⟩
    · have hgraph : {p : Y × Y | R p.1 p.2} = ⋃ n, {p : Y × Y | F n p.1 p.2} := by
        ext p
        simp only [mem_ofPred_eq, mem_iUnion, hcover]
      rw [hgraph]
      exact MeasurableSet.iUnion hB
    · intro y
      refine (countable_iUnion fun n => (hfin n y).countable).mono ?_
      intro z hz
      exact mem_iUnion.mpr ((hcover y z).mp hz)
    · intro x y
      refine Iff.trans ?_ (hred x y)
      rw [idealE, exh_iff]
      apply summable_congr
      intro i
      by_cases h : x i = y i <;> simp [indicator, rawDisagree, h, weight]
  exact choiceM_implies_nowhereTall harmonic (essentiallyCountable_implies_choiceM hEC)
    univ proper (tall_of_costsVanishOn harmonic costs)
