module

public import Paper3.Exceptional
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}
variable {δ : ℝ} {k : ℕ} {y : Time → ℝ}
theorem net (k : ℕ) (hd : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Time → ℝ), (∀ i, UnitProfile (Y i)) ∧
      ∀ n : ℕ, ∀ w : Paths n, ∃ i, ∀ z, |q w (sample k z) - Y i z| ≤ δ := by
  classical
  obtain ⟨s,hs,hf,hc⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).finite_cover_balls hd
  let _ := hf.fintype
  refine ⟨Mesh k → s,inferInstance,fun i z => (i (grid k z)).val,?_,?_⟩
  · intro i
    exact ⟨(measurable_of_countable (fun j => (i j).val)).comp (grid_meas k),
      fun z => abs_le.mpr (hs (i (grid k z)).property)⟩
  · intro n w
    have hh (j : Mesh k) : ∃ a : s, |q w (locate k j)-a.val| ≤ δ := by
      have h := hc (show q w (locate k j) ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp (q_bd _ _))
      obtain ⟨a,ha,hb⟩ := Set.mem_iUnion₂.mp h
      exact ⟨⟨a,ha⟩,(Real.dist_eq _ _ ▸ Metric.mem_ball.mp hb : |q w (locate k j)-a| < δ).le⟩
    choose i hi using hh
    exact ⟨i,fun z => hi (grid k z)⟩

theorem distance (hn : 0 < n) (w : Paths n) (z : Time)
    (ha : |q w (sample k z)-y z| ≤ δ) :
    (n:ℝ)*|q w z - y z| ≤ (∑ i, err k (w i) z) + n*δ := by
  have hq (t : Time) : (n:ℝ)*q w t = ∑ i, pair (w i) t :=
    mul_div_cancel₀ _ (by positivity)
  have hh := abs_add_le (q w z - q w (sample k z)) (q w (sample k z)-y z)
  rw [sub_add_sub_cancel] at hh
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans
  rw [mul_add]
  apply add_le_add _ (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n))
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul,mul_sub,hq,hq,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem point_gap (p : ℕ) (hy : UnitProfile y) (hn : 0 < n) (w : Paths n) (z : Time)
    (ha : |q w (sample k z)-y z| ≤ δ) :
    n/4 * q w z ^ p - ∑ i, localLine p y (w i) z ≤
    (p:ℝ)/2 * ((∑ i, err k (w i) z) + n*δ) := by
  rw [line_sum p y hn]
  have h := mul_le_mul_of_nonneg_left (line_error p (hy.2 z) (q_bd w z)) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith [mul_le_mul_of_nonneg_left (distance hn w z ha) (Nat.cast_nonneg p : (0:ℝ) ≤ p)]

theorem total_gap (p : ℕ) (L : ℝ) (hy : UnitProfile y) (hn : 0 < n) (w : Paths n)
    (ha : ∀ z, |q w (sample k z)-y z| ≤ δ) :
    actionCov p L w w/2 - total (tangent p L y) w ≤
    (p:ℝ)/2 * (total (loss L k) w + (area L).real Set.univ * (n*δ)) := by
  rw [cov_integral,tangent,total_site L (joint_line p hy),loss,total_site L (err_joint k)]
  have hq := ((q_power w p).int (area L)).const_mul ((n:ℝ)/4)
  have hl := sum_int L (joint_line p hy) w
  have he := sum_int L (err_joint k) w
  have hc : Integrable (fun _ => n*δ) (area L) := integrable_const _
  have hh := integral_mono (hq.sub hl) ((he.add hc).const_mul ((p:ℝ)/2))
    (fun z => point_gap p hy hn w z (ha z))
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  rw [integral_sub hq hl,integral_const_mul,integral_const_mul,integral_add he hc,
    integral_const,smul_eq_mul] at hh
  exact hh
end Paper3.Thermo
