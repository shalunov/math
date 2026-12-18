module

public import Paper3.LossTail
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}

theorem cover_bound (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β)
    {ι : Type} [Fintype ι] {E : Set (Paths n)} (he : MeasurableSet E)
    (F : ι → Set (Paths n)) (hf : ∀ i, MeasurableSet (F i)) (hc : ∀ w ∈ E, ∃ i, w ∈ F i)
    {A : ℝ} (ha : ∀ i, integralZ μ p β (F i) ≤ A) :
    integralZ μ p β E ≤ Fintype.card ι * A := by
  have hi := (weight_B n p hβ).int (law μ n)
  let G (i : ι) := (F i).indicator (weight p β)
  have hh (i : ι) (_ : i ∈ univ) : Integrable (G i) (law μ n) := hi.indicator (hf i)
  rw [integralZ,← integral_indicator he]
  refine (integral_mono (hi.indicator he) (integrable_finsetSum univ hh) ?_).trans ?_
  · intro w
    have hg (i : ι) (_ : i ∈ univ) : 0 ≤ G i w :=
      Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    by_cases hw : w ∈ E
    · obtain ⟨i,hi'⟩ := hc w hw
      rw [Set.indicator_of_mem hw]
      simpa only [G,Set.indicator_of_mem hi'] using single_le_sum hg (mem_univ i)
    rw [Set.indicator_of_notMem hw]
    exact sum_nonneg hg
  rw [integral_finsetSum _ hh]
  refine (sum_le_sum (g:=fun _ => A) fun i _ => ?_).trans_eq (by simp)
  unfold G
  rw [integral_indicator (hf i)]
  exact ha i

theorem upper_sets (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β)
    (b : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ E : Set (Paths n), MeasurableSet E →
    (∀ S ⊆ E, ∀ {g}, Cond μ S g → energyP p β (changeLaw μ g)-entropy μ g ≤ b) →
    integralZ μ p β E ≤ C*Real.exp (n*(b+ε)) := by
  obtain ⟨δ,hd,he⟩ := accuracy β p hε
  obtain ⟨k,hk⟩ := loss_cost μ p hβ b hd
  obtain ⟨ι,inst,Y,hy⟩ := bin_net k hd
  refine ⟨Fintype.card (Option ι),by positivity,?_⟩
  intro n hn E hE hc
  let F : Option ι → Set (Paths n)
    | none => {w | n*δ ≤ total (Thermo.loss β k) w}
    | some i => E ∩ bin β δ n (Y i)
  refine cover_bound μ p hβ hE F ?_ ?_ ?_
  · rintro (_|i)
    · exact measurableSet_le measurable_const (total_B (site_B β (err_joint k)) n).meas
    exact hE.inter (bin_meas _ _ _ _)
  · intro w hw
    rcases le_total (n*δ) (total (Thermo.loss β k) w) with h|h
    · exact ⟨none,h⟩
    obtain ⟨i,hi⟩ := hy β n w h
    exact ⟨some i,hw,hi⟩
  rintro (_|i)
  · exact (hk n).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hε.le) (Nat.cast_nonneg n)))
  exact (cell_cost hβ hn p (hE.inter (bin_meas β δ n (Y i)))
    (hc _ Set.inter_subset_left) Set.inter_subset_right).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add_right he _) (Nat.cast_nonneg n)))

theorem upper (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β)
    (r : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    region μ p β r n ≤ C*Real.exp (n*(best μ p β r+ε)) := by
  obtain ⟨C,hc,hh⟩ := upper_sets μ p hβ (best μ p β r) hε
  refine ⟨C,hc,?_⟩
  intro n hn
  apply region_inner μ p hβ r n
  intro u hu
  apply hh n hn _ (bl_meas μ code_meas u n)
  intro S hs g a
  exact le_csSup (score_bound _ _ _ _) ⟨g,a.den,a.fits hu hs,rfl⟩
end Paper3.Lap
