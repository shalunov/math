module

public import Paper3.HullCost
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
theorem hull_upper (hs : Symmetric μ) (p : ℕ) (hβ : 0 ≤ β)
    (r : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    integralZ μ p β (hull (blBall μ code r n)) ≤ C*Real.exp (n*(best μ p β r+ε)) := by
  obtain ⟨δ,hd,he⟩ := accuracy β p hε
  obtain ⟨k,hk⟩ := loss_cost μ p hβ (best μ p β r) hd
  obtain ⟨ι,inst,Y,hy⟩ := bin_net k hd
  refine ⟨Fintype.card (Option ι),by positivity,?_⟩
  intro n hn
  apply hull_inner μ p hβ r n
  intro u hu
  let E := hull (blBall μ code u n)
  have hE := hull_meas (bl_meas μ code_meas u n)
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
  have hr : reverseAll ⁻¹' (E ∩ bin β δ n (Y i)) = E ∩ bin β δ n (Y i) := by
    rw [Set.preimage_inter,bin_reverse,hull_reverse]
  exact (cell_cost hβ hn p (hE.inter (bin_meas β δ n (Y i)))
    (fun {g} a => le_csSup (score_bound μ p β r)
      ⟨g,a.den,a.hull_fits hs hr hu Set.inter_subset_left,rfl⟩) Set.inter_subset_right).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add_right he _) (Nat.cast_nonneg n)))
end Paper3.Lap
