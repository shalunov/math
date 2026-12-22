module

public import CompactScopeReplay
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Positivity

/-! Moving-measure upper bounds and compactness for the finite-level transport grid. -/

public section
open scoped ENNReal BigOperators Classical Topology
open Set MeasureTheory Filter

namespace InvariantsUniversality.Transport.FiniteObservable

section Moving

variable {X I : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- For weakly convergent laws, the mass of a moving closed neighborhood with
radius tending to zero has limsup at most the limiting mass of the closed set.
No monotonicity of the moving radii, and no compactness of the space, is needed. -/
theorem limsup_measure_cthickening_le_of_tendsto
    {L : Filter I} {μs : I → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs L (𝓝 μ)) {K : Set X} (hK : IsClosed K)
    {r : I → ℝ} (hr : Tendsto r L (𝓝 0)) :
    (L.limsup fun i => (μs i : Measure X) (Metric.cthickening (r i) K)) ≤
      (μ : Measure X) K := by
  let δ : ℕ → ℝ := fun n => 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have hanti : Antitone δ := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) 1)
  have hcof (ε : ℝ) (hε : 0 < ε) : ∃ n, 0 < δ n ∧ δ n ≤ ε := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨n, hδ n, hn.le⟩
  rw [measure_closed_eq_iInf_cthickenings (μ : Measure X) hK δ hanti hcof]
  refine le_iInf fun n => ?_
  have hev : ∀ᶠ i in L, r i ≤ δ n :=
    (hr.eventually_lt_const (hδ n)).mono fun _ => le_of_lt
  exact (Filter.limsup_le_limsup (hev.mono fun _ hi =>
    measure_mono (Metric.cthickening_mono hi K))).trans
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ Metric.isClosed_cthickening)

/-- Full mass in moving closed neighborhoods passes to exact closed support. -/
theorem measure_eq_one_of_eventually_cthickening_eq_one
    {L : Filter I} [NeBot L] {μs : I → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs L (𝓝 μ)) {K : Set X} (hK : IsClosed K)
    {r : I → ℝ} (hr : Tendsto r L (𝓝 0))
    (hs : ∀ᶠ i in L, (μs i : Measure X) (Metric.cthickening (r i) K) = 1) :
    (μ : Measure X) K = 1 := by
  have hb := limsup_measure_cthickening_le_of_tendsto hμ hK hr
  rw [Filter.limsup_congr hs, Filter.limsup_const] at hb
  exact le_antisymm (prob_le_one (μ := (μ : Measure X))) hb

/-- The real-valued mass version, with an arbitrary strict tolerance. -/
theorem eventually_measureReal_cthickening_lt_of_tendsto
    {L : Filter I} {μs : I → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs L (𝓝 μ)) {K : Set X} (hK : IsClosed K)
    {r : I → ℝ} (hr : Tendsto r L (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, (μs i : Measure X).real (Metric.cthickening (r i) K) <
      (μ : Measure X).real K + ε := by
  have hlo : (μ : Measure X) K <
      ENNReal.ofReal ((μ : Measure X).real K + ε) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure X) K)]
    simp only [measureReal_def]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)
  have h := eventually_lt_of_limsup_lt
    ((limsup_measure_cthickening_le_of_tendsto hμ hK hr).trans_lt hlo)
  filter_upwards [h] with i hi
  have hfin : ENNReal.ofReal ((μ : Measure X).real K + ε) ≠ ∞ := ENNReal.ofReal_ne_top
  have ht := ENNReal.toReal_strict_mono hfin hi
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  exact ht

/-- On a finite list of closed levels, the moving open-thickening score is
eventually below the original closed-level score plus any positive tolerance. -/
theorem eventually_sum_measureReal_thickening_le_of_tendsto
    {R : Type*} [Fintype R] {L : Filter I} {μs : I → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμ : Tendsto μs L (𝓝 μ))
    (K : R → Set X) (hK : ∀ j, IsClosed (K j))
    {r : I → ℝ} (hr : Tendsto r L (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, (∑ j, (μs i : Measure X).real (Metric.thickening (r i) (K j))) ≤
      (∑ j, (μ : Measure X).real (K j)) + ε := by
  let d : ℝ := ε / ((Fintype.card R : ℝ) + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : (Fintype.card R : ℝ) * d ≤ ε := by
    calc
      (Fintype.card R : ℝ) * d ≤ ((Fintype.card R : ℝ) + 1) * d := by gcongr; linarith
      _ = ε := by dsimp [d]; field_simp
  have hv : ∀ j : R, ∀ᶠ i in L, (μs i : Measure X).real (Metric.cthickening (r i) (K j)) <
      (μ : Measure X).real (K j) + d :=
    fun j => eventually_measureReal_cthickening_lt_of_tendsto hμ (hK j) hr hd
  filter_upwards [Filter.eventually_all.mpr hv] with i hi
  calc
    (∑ j, (μs i : Measure X).real (Metric.thickening (r i) (K j))) ≤
        ∑ j, ((μ : Measure X).real (K j) + d) :=
      Finset.sum_le_sum fun j _ =>
        (ENNReal.toReal_mono (measure_ne_top (μs i : Measure X) _) (measure_mono
          (Metric.thickening_subset_cthickening (r i) (K j)))).trans (hi j).le
    _ = (∑ j, (μ : Measure X).real (K j)) + (Fintype.card R : ℝ) * d := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ _ := add_le_add_right hd' _

end Moving

section Compact

variable {A B : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]

/-- The fixed-marginal probability-coupling set is compact for the narrow topology. -/
theorem isCompact_probabilityCouplings (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B) :
    IsCompact {γ : ProbabilityMeasure (A × B) | γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν} := by
  have hfst : IsClosed {γ : ProbabilityMeasure (A × B) | γ.map Prod.fst = μ} :=
    isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
  have hsnd : IsClosed {γ : ProbabilityMeasure (A × B) | γ.map Prod.snd = ν} :=
    isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const
  exact (hfst.inter hsnd).isCompact

/-- A sequence of actual couplings has a narrow limit along a cofinal filter,
still with both exact marginals. An ultrafilter avoids unnecessary
metrizability of the space of probability measures. -/
theorem exists_cofinal_probabilityCoupling_limit (μ : ProbabilityMeasure A)
    (ν : ProbabilityMeasure B) (γ : ℕ → ProbabilityMeasure (A × B))
    (hγx : ∀ n, (γ n).map Prod.fst = μ) (hγy : ∀ n, (γ n).map Prod.snd = ν) :
    ∃ (u : Ultrafilter ℕ) (γ₀ : ProbabilityMeasure (A × B)),
      (u : Filter ℕ) ≤ atTop ∧ Tendsto γ (u : Filter ℕ) (𝓝 γ₀) ∧
        γ₀.map Prod.fst = μ ∧ γ₀.map Prod.snd = ν := by
  obtain ⟨u, hu⟩ := Filter.exists_ultrafilter_le (atTop : Filter ℕ)
  let C := {γ : ProbabilityMeasure (A × B) | γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν}
  have hC : C ∈ u.map γ := by
    rw [← Ultrafilter.mem_coe, Ultrafilter.coe_map, Filter.mem_map]
    exact Filter.Eventually.of_forall fun n => ⟨hγx n, hγy n⟩
  obtain ⟨γ₀, hγ₀, hlim⟩ := (isCompact_probabilityCouplings μ ν).ultrafilter_le_nhds' (u.map γ) hC
  exact ⟨u, γ₀, hu, by simpa only [Ultrafilter.coe_map, Filter.Tendsto] using hlim, hγ₀.1, hγ₀.2⟩

/-- Moving support and both probability budgets survive a single common
narrow compactness limit. -/
theorem exists_probabilityCoupling_on_closed_of_shrinking_support
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (γ : ℕ → ProbabilityMeasure (A × B))
    (hγx : ∀ n, (γ n).map Prod.fst = μ) (hγy : ∀ n, (γ n).map Prod.snd = ν)
    {K : Set (A × B)} (hK : IsClosed K)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, (γ n : Measure (A × B)) (Metric.cthickening (r n) K) = 1) :
    ∃ γ₀ : ProbabilityMeasure (A × B),
      γ₀.map Prod.fst = μ ∧ γ₀.map Prod.snd = ν ∧ (γ₀ : Measure (A × B)) K = 1 := by
  obtain ⟨u, γ₀, hu, hlim, hx, hy⟩ := exists_cofinal_probabilityCoupling_limit μ ν γ hγx hγy
  exact ⟨γ₀, hx, hy, measure_eq_one_of_eventually_cthickening_eq_one hlim hK
    (hr.mono_left hu) (hs.filter_mono hu)⟩

end Compact

end InvariantsUniversality.Transport.FiniteObservable

