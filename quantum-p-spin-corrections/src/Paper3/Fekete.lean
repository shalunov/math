module

public import Paper3.Superadd
public import Mathlib.Analysis.Subadditive
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology
namespace Paper3
open Interp
variable (ν : Measure Loop) [IsFiniteMeasure ν]

theorem corrected_ceiling (hv : 0 < ν.real Set.univ) (n p : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    correctedLog ν p L n ≤ n * Real.log (ν.real Set.univ) := by
  let μ := law ν n
  have hm := law_pos ν hv n
  obtain ⟨hi,he⟩ := corrected_first μ p L
  have hp (g : Couplings n p) := Real.exp_log (corrected_pos μ hm hL g)
  have hj : Real.exp (correctedLog ν p L n) ≤ μ.real Set.univ := by
    have hb : Integrable (fun g : Couplings n p => Real.exp (Real.log (correctedZ μ L g)))
        (disorder n p) := by simp only [hp]; exact hi
    have h := Conc.jensen (corrected_log_int μ hm p hL) hb
    simp only [hp,he] at h
    exact h
  have h := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp,show μ.real Set.univ = (ν.real Set.univ)^n from law_mass ν n,Real.log_pow] at h
  exact h

theorem fekete_pos (f : ℕ → ℝ) (a : ℝ) (ha : ∀ n : ℕ, f n ≤ n*a)
    (h : ∀ r t, 0 < r → 0 < t → f r + f t ≤ f (r+t)) :
    ∃ b : ℝ, Tendsto (fun n : ℕ => f n / n) atTop (𝓝 b) ∧
      (∀ n : ℕ, 0 < n → f n / n ≤ b) ∧ b ≤ a := by
  let u (n : ℕ) := if n = 0 then (0:ℝ) else -f n
  have hs : Subadditive u := by
    intro r t
    by_cases hr : r = 0
    · simp [hr,u]
    by_cases ht : t = 0
    · simp [ht,u]
    simp only [u,if_neg hr,if_neg ht,if_neg (show r+t ≠ 0 by omega)]
    linarith [h r t (by omega) (by omega)]
  have he (n : ℕ) (hn : 0 < n) : -(u n / n) = f n / n := by
    simp [u,hn.ne',neg_div]
  have hu (n : ℕ) (hn : 0 < n) : f n / n ≤ a := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<n),mul_comm]; exact ha n
  have hb : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨min 0 (-a), ?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with hn|hn
    · simp [hn]
    · exact (min_le_right _ _).trans (neg_le.mp (by rw [he n hn]; exact hu n hn))
  have ht : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 (-hs.lim)) :=
    (hs.tendsto_lim hb).neg.congr' ((eventually_gt_atTop 0).mono he)
  refine ⟨_,ht,fun n hn => ?_, le_of_tendsto ht ((eventually_gt_atTop 0).mono hu)⟩
  rw [← he n hn]
  exact neg_le_neg (hs.lim_le_div hb hn.ne')

theorem corrected_limit (hv : 0 < ν.real Set.univ) {p : ℕ} (hp : 2 ≤ p) (he : Even p)
    {L : ℝ} (hL : 0 < L) :
    ∃ b : ℝ, Tendsto (fun n : ℕ => correctedLog ν p L n / n) atTop (𝓝 b) ∧
    (∀ n : ℕ, 0 < n → correctedLog ν p L n / n ≤ b) ∧ b ≤ Real.log (ν.real Set.univ) :=
  fekete_pos _ _ (fun n => corrected_ceiling ν hv n p hL.le)
    (corrected_superadditivity ν hv p hp he L hL)
end Paper3
