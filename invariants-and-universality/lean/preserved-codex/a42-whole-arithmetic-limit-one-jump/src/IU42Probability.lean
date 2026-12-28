/-
Probability tools for the interval game and the rounding argument.
Only countable additivity and the first Borel--Cantelli lemma are used here.
-/
import IU42Counterplay
import Steifer.Contraction
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

open Set MeasureTheory Filter Topology
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace IUA42.Prob

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem atMostOne (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

theorem sum_disjoint {ι : Type} [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : ι → Set Ω} (hm : ∀ i, MeasurableSet (A i))
    (hd : ∀ i j x, x ∈ A i → x ∈ A j → i = j) : ∑ i, μ.real (A i) ≤ 1 := by
  have hp : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun {x} hi hj => hij (hd i j x hi hj)
  rw [← measureReal_iUnion_fintype hp hm]
  exact atMostOne _ _

theorem finite_average {k : ℕ} (hk : 0 < k) {A : ℕ → Set Ω}
    (hm : ∀ i, MeasurableSet (A i)) (hd : ∀ i j x, x ∈ A i → x ∈ A j → i = j)
    (μ : Measure Ω) [IsProbabilityMeasure μ] : ∃ i < k, μ.real (A i) ≤ 1 / (k : ℝ) := by
  have ht := sum_disjoint (A := fun i : Fin k => A i.val) μ
    (fun i => hm i.val) (fun i j x hi hj => Fin.ext (hd _ _ x hi hj))
  by_contra! hn
  have hs : ∑ _i : Fin k, (1 : ℝ) / k < ∑ i : Fin k, μ.real (A i.val) :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,hk⟩⟩)
      (fun i _ => hn i.val i.isLt)
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have he : ∑ _i : Fin k, (1 : ℝ) / k = 1 := by
    simp [hp.ne']
  linarith

theorem avoid {s : ℕ → Set Ω} (h : Summable fun n => μ.real (s n)) :
    ∀ᵐ x ∂μ, Late fun n => x ∉ s n := by
  have he (n) : ENNReal.ofReal (μ.real (s n)) = μ (s n) :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hf : (∑' i, μ (s i)) ≠ ∞ := by
    simpa only [he] using h.tsum_ofReal_lt_top.ne
  filter_upwards [ae_eventually_notMem hf] with x hx
  exact eventually_atTop.1 hx

omit [IsProbabilityMeasure μ] in
theorem positive_meets {s : Set Ω} (h : 0 < μ.real s) {P : Ω → Prop}
    (hp : ∀ᵐ x ∂μ, P x) : ∃ x ∈ s, P x := by
  have hf : μ s ≠ 0 := fun hz => h.ne' (by simp [measureReal_def,hz])
  exact ((frequently_ae_mem_iff.mpr hf).and_eventually hp).exists

theorem large_stage {s : ℕ → Set Ω} (h : Monotone s) {c : ℝ}
    (hc : c < μ.real (⋃ i, s i)) : ∃ i, c < μ.real (s i) := by
  have ht : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ i, s i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop h)
  exact (ht.eventually (lt_mem_nhds hc)).exists

theorem large_inter {s : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (s n)) (h : Antitone s) {c : ℝ}
    (hc : ∀ n, c ≤ μ.real (s n)) : c ≤ μ.real (⋂ i, s i) := by
  have ht : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋂ i, s i))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet) h ⟨0,measure_ne_top _ _⟩)
  exact ge_of_tendsto ht (Eventually.of_forall hc)

end IUA42.Prob
