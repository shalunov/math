module

public import SKFockStieltjesStatic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology BigOperators

noncomputable def cutoffStep (n : ℕ) : ℝ := (n : ℝ)+1

theorem cutoffStep_pos (n : ℕ) : 0 < cutoffStep n := by unfold cutoffStep; positivity

noncomputable def cutoffIndex (n : ℕ) (w : ℝ) : ℕ := ⌈cutoffStep n * w⌉₊

noncomputable def cutoffGrid (n : ℕ) (j : Fin ((n+1)^2)) : ℝ :=
  ((j.val+1 : ℕ) : ℝ)/cutoffStep n

theorem cutoffGrid_pos (n : ℕ) (j : Fin ((n+1)^2)) : 0 < cutoffGrid n j := by
  unfold cutoffGrid
  exact div_pos (by positivity) (cutoffStep_pos n)

noncomputable def cutoffRounded (n : ℕ) (w : ℝ) : ℝ :=
  (cutoffIndex n w : ℝ)/cutoffStep n

def cutoffActive (n : ℕ) : Set ℝ := {w | 0 < w ∧ cutoffIndex n w ≤ (n+1)^2}

def cutoffCell (n : ℕ) (j : Fin ((n+1)^2)) : Set ℝ :=
  {w | 0 < w ∧ cutoffIndex n w = j.val+1}

theorem cutoffIndex_measurable (n : ℕ) : Measurable (cutoffIndex n) :=
  Nat.measurable_ceil.comp (measurable_const.mul measurable_id)

theorem cutoffActive_measurable (n : ℕ) : MeasurableSet (cutoffActive n) :=
  measurableSet_Ioi.inter ((cutoffIndex_measurable n) measurableSet_Iic)

theorem cutoffCell_measurable (n : ℕ) (j : Fin ((n+1)^2)) :
    MeasurableSet (cutoffCell n j) :=
  measurableSet_Ioi.inter ((cutoffIndex_measurable n) (measurableSet_singleton _))

theorem cutoffRounded_measurable (n : ℕ) : Measurable (cutoffRounded n) := by
  have h : Measurable (fun j : ℕ => (j : ℝ)) := Measurable.of_discrete
  exact (h.comp (cutoffIndex_measurable n)).div_const _

theorem cutoffRounded_bounds (n : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    w ≤ cutoffRounded n w ∧ cutoffRounded n w < w + zeroClock n := by
  have hpos := cutoffStep_pos n
  constructor
  · apply (le_div_iff₀ hpos).2
    exact (mul_comm w (cutoffStep n)).le.trans (Nat.le_ceil _)
  · apply (div_lt_iff₀ hpos).2
    change ((⌈cutoffStep n*w⌉₊ : ℕ) : ℝ) < (w+zeroClock n)*cutoffStep n
    have hz : zeroClock n * cutoffStep n = 1 := by
      change (1 / cutoffStep n) * cutoffStep n = 1
      exact div_mul_cancel₀ _ hpos.ne'
    rw [add_mul, hz, mul_comm w]
    exact Nat.ceil_lt_add_one (mul_nonneg hpos.le hw)

theorem cutoffRounded_tendsto (w : ℝ) (hw : 0 ≤ w) :
    Tendsto (fun n => cutoffRounded n w) atTop (𝓝 w) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun n : ℕ => cutoffRounded n w)
    (h := fun n => w + zeroClock n) tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x := w)).add zeroClock_tendsto)
  · intro n; exact (cutoffRounded_bounds n w hw).1
  · intro n; exact (cutoffRounded_bounds n w hw).2.le

theorem cutoffActive_eventually (w : ℝ) (hw : 0 < w) :
    ∀ᶠ n : ℕ in atTop, w ∈ cutoffActive n := by
  have hLarge : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hLarge.eventually (eventually_ge_atTop w)] with n hn
  refine ⟨hw, Nat.ceil_le.mpr ?_⟩
  have hn' : w ≤ cutoffStep n := by dsimp [cutoffStep]; linarith
  push_cast
  have hh := mul_le_mul_of_nonneg_left hn' (cutoffStep_pos n).le
  simpa [cutoffStep, pow_two] using hh

/-- Exact unit-mass oscillator loading for coupling g=sqrt(weight). -/
noncomputable def bareKernel (x w : ℝ) : ℝ := 2*w/(w^2+x)

theorem bareKernel_pos (x w : ℝ) (hx : 0 ≤ x) (hw : 0 < w) :
    0 ≤ bareKernel x w := by unfold bareKernel; positivity

theorem bareKernel_le (x w : ℝ) (hx : 0 ≤ x) (hw : 0 < w) :
    bareKernel x w ≤ 2/w := by
  unfold bareKernel
  apply (div_le_div_iff₀ (by positivity) hw).mpr
  nlinarith

theorem bareKernel_zero (w : ℝ) (hw : 0 < w) : bareKernel 0 w = 2/w := by
  unfold bareKernel
  simp only [add_zero]
  field_simp [hw.ne']

noncomputable def bareCutIntegrand (n : ℕ) (x : ℝ) (w : ℝ) : ℝ :=
  (cutoffActive n).indicator (fun w => bareKernel x (cutoffRounded n w)) w

theorem bareCutIntegrand_measurable (n : ℕ) (x : ℝ) : Measurable (bareCutIntegrand n x) := by
  apply Measurable.indicator _ (cutoffActive_measurable n)
  have h := cutoffRounded_measurable n
  unfold bareKernel
  fun_prop

theorem bareCutIntegrand_bound (n : ℕ) (x w : ℝ) (hx : 0 ≤ x) (hw : 0 < w) :
    0 ≤ bareCutIntegrand n x w ∧ bareCutIntegrand n x w ≤ 2/w := by
  by_cases hact : w ∈ cutoffActive n
  · rw [bareCutIntegrand, indicator_of_mem hact]
    have hround := (cutoffRounded_bounds n w hw.le).1
    have hpos := hw.trans_le hround
    exact ⟨bareKernel_pos x _ hx hpos, (bareKernel_le x _ hx hpos).trans
      (div_le_div_of_nonneg_left (by norm_num) hw hround)⟩
  · rw [bareCutIntegrand, indicator_of_notMem hact]
    exact ⟨le_rfl, by positivity⟩

theorem bareCutIntegrand_tendsto (x w : ℝ) (hx : 0 ≤ x) (hw : 0 < w) :
    Tendsto (fun n => bareCutIntegrand n x w) atTop (𝓝 (bareKernel x w)) := by
  have h := cutoffRounded_tendsto w hw.le
  have hden : w^2+x ≠ 0 := (show 0 < w^2+x by positivity).ne'
  have h' : Tendsto (fun n => bareKernel x (cutoffRounded n w)) atTop (𝓝 (bareKernel x w)) :=
    (tendsto_const_nhds.mul h).div ((h.pow 2).add tendsto_const_nhds) hden
  refine h'.congr' ?_
  filter_upwards [cutoffActive_eventually w hw] with n hn
  rw [bareCutIntegrand, indicator_of_mem hn]

noncomputable def cutoffWeight (μ : Measure ℝ) (n : ℕ) (j : Fin ((n+1)^2)) : ℝ :=
  μ.real (cutoffCell n j)

theorem cutoff_partition_eq (n : ℕ) (f : ℝ → ℝ) (w : ℝ) :
    (cutoffActive n).indicator (fun w => f (cutoffRounded n w)) w =
    ∑ j : Fin ((n+1)^2), (cutoffCell n j).indicator (fun _ : ℝ => f (cutoffGrid n j)) w := by
  classical
  by_cases h : w ∈ cutoffActive n
  · have hw := h.1
    have hi : 0 < cutoffIndex n w := by
      have hpos : 0 < cutoffStep n * w := mul_pos (cutoffStep_pos n) hw
      have hle := Nat.le_ceil (cutoffStep n * w)
      change cutoffStep n*w ≤ (cutoffIndex n w : ℝ) at hle
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hle
      exact hpos.not_ge hle
    let j : Fin ((n+1)^2) := ⟨cutoffIndex n w-1, by have := h.2; omega⟩
    have hj : j.val+1 = cutoffIndex n w := by dsimp [j]; omega
    have hjw : w ∈ cutoffCell n j := ⟨hw,hj.symm⟩
    have heq : cutoffRounded n w = cutoffGrid n j := by unfold cutoffRounded cutoffGrid; rw [hj]
    rw [indicator_of_mem h, Finset.sum_eq_single j, indicator_of_mem hjw, heq]
    · intro i _ hine
      apply indicator_of_notMem
      intro hiw
      have hie := hiw.2
      apply hine (Fin.ext (by omega))
    · simp
  · rw [indicator_of_notMem h]
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply indicator_of_notMem
    intro hjw
    have hje := hjw.2
    apply h
    exact ⟨hjw.1, by have := j.isLt; omega⟩

/-- Independently of any oscillator ground-state or spin path limit: finite
positive cutoffs give literal finite oscillator sums converging on the entire
positive squared-frequency axis (including static). At x=0 they never
increase the exact canonical static loading; hence preserve any strict margin. -/
theorem original_bare_cutoff_axis (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0 < w) (hχ : Integrable (fun w => 2/w) μ) :
    ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n => ∑ j : Fin ((n+1)^2),
        2*cutoffGrid n j*(Real.sqrt (cutoffWeight μ n j))^2/((cutoffGrid n j)^2+x))
        atTop (𝓝 (∫ w, bareKernel x w ∂μ)) ∧
      ∀ n, (∑ j : Fin ((n+1)^2),
        2*cutoffGrid n j*(Real.sqrt (cutoffWeight μ n j))^2/((cutoffGrid n j)^2+x)) ≤
        ∫ w, 2/w ∂μ := by
  intro x hx
  let C n := ∑ j : Fin ((n+1)^2),
    2*cutoffGrid n j*(Real.sqrt (cutoffWeight μ n j))^2/((cutoffGrid n j)^2+x)
  have hC (n : ℕ) : (∫ w, bareCutIntegrand n x w ∂μ) = C n := by
    have ht : bareCutIntegrand n x = fun w => ∑ j : Fin ((n+1)^2),
        (cutoffCell n j).indicator (fun _ : ℝ => bareKernel x (cutoffGrid n j)) w :=
      funext (cutoff_partition_eq n (bareKernel x))
    rw [ht, integral_finsetSum Finset.univ (fun j _ =>
      (integrable_const _).indicator (cutoffCell_measurable n j))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator (cutoffCell_measurable n j), setIntegral_const]
    change cutoffWeight μ n j * bareKernel x (cutoffGrid n j) =
      2*cutoffGrid n j*(Real.sqrt (cutoffWeight μ n j))^2/((cutoffGrid n j)^2+x)
    have hh : 0 ≤ cutoffWeight μ n j := measureReal_nonneg
    rw [Real.sq_sqrt hh, bareKernel]
    ring
  have hh := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n w => bareCutIntegrand n x w) (f := fun w => bareKernel x w)
    (fun w => 2/w)
    (fun n => (bareCutIntegrand_measurable n x).aestronglyMeasurable)
    hχ (fun n => by
      filter_upwards [hpos] with w hw
      obtain ⟨hn, hb⟩ := bareCutIntegrand_bound n x w hx hw
      rwa [Real.norm_of_nonneg hn])
    (by filter_upwards [hpos] with w hw; exact bareCutIntegrand_tendsto x w hx hw)
  refine ⟨hh.congr hC, fun n => ?_⟩
  change C n ≤ _
  rw [← hC]
  refine integral_mono_of_nonneg ?_ hχ ?_
  · filter_upwards [hpos] with w hw
    exact (bareCutIntegrand_bound n x w hx hw).1
  · filter_upwards [hpos] with w hw
    exact (bareCutIntegrand_bound n x w hx hw).2

end SKFock

#print axioms SKFock.cutoff_partition_eq
#print axioms SKFock.original_bare_cutoff_axis
