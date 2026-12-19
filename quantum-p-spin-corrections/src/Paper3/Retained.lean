module

public import Paper3.CollisionMaximum
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
open scoped Classical
def retained (g : Couplings n p) := peak (keep g)
def retainedMean (n p : ℕ) := (∫ g, retained g ∂disorder n p)/n

theorem gap (g : Couplings n p) : |retained g-peak g| ≤ noise g := by
  obtain ⟨x,hx⟩ := peak_point g
  obtain ⟨y,hy⟩ := peak_point (keep g)
  unfold retained
  rw [hx,hy,abs_le]
  constructor
  · have hh := below (keep g) x
    rw [hy] at hh
    linarith [decomposition g x,(abs_le.mp (noise_bound g x)).2]
  have hh := below g y
  rw [hx] at hh
  linarith [decomposition g y,(abs_le.mp (noise_bound g y)).1]

theorem retained_meas (n p : ℕ) : Measurable (retained (n:=n) (p:=p)) := by
  apply (peak_meas n p).comp (f:=keep)
  apply measurable_pi_iff.mpr
  intro w
  by_cases h : Function.Injective w
  · simp only [keep,if_pos h]; exact measurable_pi_apply _
  simp only [keep,if_neg h]; exact measurable_const

theorem retained_int (n p : ℕ) : Integrable retained (disorder n p) := by
  apply ((peak_int n p).abs.add (noise_int n p)).mono' (retained_meas n p).aestronglyMeasurable
  apply ae_of_all
  intro g
  rw [Real.norm_eq_abs,Pi.add_apply,abs_le]
  have hh := abs_le.mp (gap g)
  constructor <;> linarith [le_abs_self (peak g),neg_le_abs (peak g)]

theorem retained_coord (n p : ℕ) : Conc.coord (retained (n:=n) (p:=p)) (radial n p) := by
  intro w g u v
  have e (a : ℝ) : keep (Function.update g w a) =
      Function.update (keep g) w (if Function.Injective w then a else 0) := by
    funext i
    by_cases h : i = w
    · subst i; simp [keep]
    simp [keep,h]
  dsimp only [retained]
  rw [e,e]
  by_cases h : Function.Injective w
  · simp only [if_pos h]; exact peak_coord n p w (keep g) u v
  simp only [if_neg h,sub_self,abs_zero,abs_nonneg]

theorem retained_centered (hn : 0 < n) (p : ℕ) : centered (retained (n:=n) (p:=p)) 1 := by
  intro s
  have h := Conc.centered (retained_meas n p) (retained_int n p) (retained_coord n p) s
  have he : (Fintype.card (Word n p) : ℝ) * (s*radial n p)^2 = n*s^2*(1:ℝ)^2/2 := by
    rw [mul_pow,radial,Real.sq_sqrt (by positivity)]
    simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    field_simp
  rw [he] at h
  exact h

theorem mean_gap (hn : 0 < n) (hp : 2 ≤ p) :
    |retainedMean n p - maximum n p| ≤ errorCap n p/n := by
  rw [retainedMean,maximum,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),
    ← integral_sub (retained_int n p) (peak_int n p)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ (noise_estimate hn hp))
  exact integral_mono ((retained_int n p).sub (peak_int n p)).abs (noise_int n p) gap

theorem error_vanish (p : ℕ) :
    Tendsto (fun n : ℕ => errorCap n p/n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := (((tendsto_const_nhds (x:=(p.choose 2:ℝ))).mul
    (h.add (h.pow 2))).mul_const (Real.log 2)).sqrt
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero,zero_mul,Real.sqrt_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold errorCap
  have he : (p.choose 2:ℝ)*(1/n+(1/n)^2)*Real.log 2 =
      ((p.choose 2:ℝ)*(n+1)*Real.log 2)/(n:ℝ)^2 := by field_simp
  rw [he,Real.sqrt_div (by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity),
    Real.sqrt_sq (Nat.cast_nonneg n)]

theorem retained_gap_zero (hp : 2 ≤ p) :
    Tendsto (fun n => retainedMean n p - maximum n p) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (error_vanish p)
    (Eventually.of_forall fun _ => abs_nonneg _) ((eventually_gt_atTop 0).mono fun _ hn => mean_gap hn hp)
end Paper3.High
