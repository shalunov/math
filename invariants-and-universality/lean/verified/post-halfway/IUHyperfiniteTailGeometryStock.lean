import IUCantorBoundaryBlocksStock

namespace InvariantsUniversality.HyperfiniteFlips
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
open JPCube (fairHaar)
open Chapter4.Eggleston

/-- The exact tail section after putting a finite word in front of a fresh Haar stream. -/
def tail (n : ℕ) (a : Cantor) (A : Set Cantor) : Set Cantor :=
  fillCantorPrefix n a ⁻¹' A

theorem tail_closed (n : ℕ) (a : Cantor) {A : Set Cantor} (hA : IsClosed A) :
    IsClosed (tail n a A) := hA.preimage (fillCantorPrefix_continuous _ _)

theorem eventually_small_tail_failure {A : Set Cantor} (hA : MeasurableSet A)
    (hpos : 0 < fairHaar A) {ε : ℝ≥0∞} (hε : 0 < ε) (hεt : ε ≠ ∞) :
    ∃ a ∈ A, ∃ N : ℕ, ∀ n ≥ N, fairHaar (tail n a A)ᶜ < ε := by
  have hAE := haar_dyadic_density_ae Aᶜ hA.compl
  have hnon : ∃ a ∈ A, Tendsto
      (fun n => cantorPrefixObservations.density fairHaar Aᶜ n a) atTop
      (𝓝 (Aᶜ.indicator (1 : Cantor → ℝ) a)) := by
    by_contra! hn
    exact hpos.ne' (measure_eq_zero_iff_ae_notMem.mpr
      (hAE.mono fun a h ha => hn a ha h))
  obtain ⟨a,ha,hlim⟩ := hnon
  have hlim0 : Tendsto (fun n =>
      cantorPrefixObservations.density fairHaar Aᶜ n a) atTop (𝓝 0) := by
    simpa [ha] using hlim
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim0).2 _ hεr)
  refine ⟨a,ha,N,fun n hn => ?_⟩
  apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) hεt).mp
  have he := haarCylinderProbability_real n a hA.compl
  rw [← map_fill_fairHaar, measureReal_def,
    Measure.map_apply (fillCantorPrefix_continuous n a).measurable hA.compl] at he
  have hsmall := hN n hn
  rw [← he] at hsmall
  exact hsmall

universe u

/-- One common physical finishing length for finitely many distinct previous classes.
The old lengths can differ; only the new length is synchronized. -/
theorem synchronized_tail_extension {ι : Type u} [Fintype ι]
    (A : ι → Set Cantor) (mA : ∀ i, MeasurableSet (A i))
    (pA : ∀ i, 0 < fairHaar (A i)) (old : ι → ℕ) (bound : ℕ) :
    ∃ (L : ℕ) (a : ι → Cantor), bound < L ∧ (∀ i, old i < L) ∧
      0 < fairHaar (⋂ i, tail (L-old i) (a i) (A i)) := by
  classical
  let d : ℝ≥0∞ := ((Fintype.card ι + 1 : ℕ) : ℝ≥0∞)⁻¹
  have h0 : (((Fintype.card ι + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by simp
  have d0 : 0 < d := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have dt : d ≠ ∞ := ENNReal.inv_ne_top.mpr h0
  have hsmall : (Fintype.card ι : ℝ≥0∞) * d < 1 := by
    calc
      (Fintype.card ι : ℝ≥0∞) * d < ((Fintype.card ι + 1 : ℕ) : ℝ≥0∞) * d := by
        rw [mul_comm _ d, mul_comm _ d]
        exact ENNReal.mul_lt_mul_right d0.ne' dt (by exact_mod_cast Nat.lt_succ_self _)
      _ = 1 := ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)
  choose a ha N hN using fun i => eventually_small_tail_failure (mA i) (pA i) d0 dt
  let L := max (bound+1) (Finset.univ.sup fun i => old i + N i + 1)
  have hb : bound < L := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hL (i : ι) : old i + N i + 1 ≤ L :=
    (Finset.le_sup (f := fun i => old i + N i + 1) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  let T (i : ι) := tail (L-old i) (a i) (A i)
  have hmT (i : ι) : MeasurableSet (T i) :=
    (mA i).preimage (fillCantorPrefix_continuous _ _).measurable
  have hTd (i : ι) : fairHaar (T i)ᶜ ≤ d := (hN i (L-old i) (by have e := hL i; omega)).le
  have hB : fairHaar (⋃ i, (T i)ᶜ) < 1 := calc
    fairHaar (⋃ i, (T i)ᶜ) ≤ ∑' i, fairHaar (T i)ᶜ := measure_iUnion_le _
    _ ≤ ∑' _ : ι, d := ENNReal.tsum_le_tsum hTd
    _ = (Fintype.card ι : ℝ≥0∞) * d := by
      simp only [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ < 1 := hsmall
  refine ⟨L,a,hb,fun i => by have e := hL i; omega,?_⟩
  have he : ⋂ i, T i = (⋃ i, (T i)ᶜ)ᶜ := by
    simp only [compl_iUnion,compl_compl]
  change 0 < fairHaar (⋂ i, T i)
  rw [he,measure_compl (MeasurableSet.iUnion fun i => (hmT i).compl) (measure_ne_top _ _),
    measure_univ]
  exact tsub_pos_of_lt hB

#print axioms eventually_small_tail_failure
#print axioms synchronized_tail_extension
end InvariantsUniversality.HyperfiniteFlips
