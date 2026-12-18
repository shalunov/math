module

public import Paper3.Free
@[expose] public section

noncomputable section
open MeasureTheory Matrix Finset NormedSpace ProbabilityTheory
namespace Paper3
variable {n p : ℕ}
def shift (d x : Spin n) : Spin n := fun i => xor (d i) (x i)
def move (d : Spin n) : Spin n ≃ Spin n where
  toFun := shift d
  invFun := shift d
  left_inv x := by funext i; simp [shift]
  right_inv x := by funext i; simp [shift]

theorem move_flip (d x : Spin n) (i : Fin n) :
    flip i (shift d x) = shift (flip i d) x := by
  funext j
  by_cases h : j = i
  · subst j; cases hd : d i <;> cases hx : x i <;> simp [shift,flip,hd,hx]
  · simp [flip,shift,h]

def weighted (V h : Spin n → ℝ) (d : Spin n) (Γ t : ℝ) (k : ℕ) :=
  ∑ x, Real.exp (h x) * iter V Γ (seed x) k (shift d x) t

def offset (V h : Spin n → ℝ) (d : Spin n) (i : Fin n) (s : ℝ) (x : Spin n) :=
  h x + s * (V (shift (flip i d) x) - V (shift d x))

theorem offset_total (V h : Spin n → ℝ) (d : Spin n) (i : Fin n) (s : ℝ) :
    ∑ x, offset V h d i s x = ∑ x, h x := by
  simp only [offset,sum_add_distrib,← mul_sum,sum_sub_distrib]
  rw [show ∑ x, V (shift (flip i d) x) = ∑ x, V x from (move (flip i d)).sum_comp V,
    show ∑ x, V (shift d x) = ∑ x, V x from (move d).sum_comp V]
  ring

theorem weighted_cont (V h : Spin n → ℝ) (d : Spin n) (Γ : ℝ) (k : ℕ) :
    Continuous (fun s => ∑ i : Fin n, Γ * weighted V (offset V h d i s) (flip i d) Γ s k) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro x _
  exact ((show Continuous (fun s => offset V h d i s x) by unfold offset; fun_prop).rexp).mul
    (iter_cont (F:=seed x) (fun _ => continuous_const) k _)

theorem weighted_step (V h : Spin n → ℝ) (d : Spin n) (Γ t : ℝ) (k : ℕ) :
    weighted V h d Γ t (k+1) =
    ∫ s in (0:ℝ)..t, ∑ i : Fin n, Γ * weighted V (offset V h d i s) (flip i d) Γ s k := by
  unfold weighted
  simp only [iter,nextJump,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro s _
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    simp only [offset,edge,move_flip,Real.exp_add]
    ring
  · intro x _
    exact (continuous_const.mul (integrand_cont V Γ (shift d x)
      (iter_cont (F:=seed x) (fun _ => continuous_const) k))).intervalIntegrable _ _

theorem weighted_lower (V : Spin n → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (k : ℕ) (d : Spin n) (h : Spin n → ℝ) (t c : ℝ) (ht : 0 ≤ t)
    (hc : ∑ x, h x = (2:ℝ)^n * c) :
    weighted 0 (fun _ => c) d Γ t k ≤ weighted V h d Γ t k := by
  induction k generalizing d h t with
  | zero =>
    by_cases hd : d = (fun _ => false)
    · subst d
      have he (x : Spin n) : shift (fun _ => false) x = x := by funext i; simp [shift]
      simp only [weighted,iter,seed,he,if_true,mul_one]
      have h₁ (x : Spin n) : (h x - c + 1) * Real.exp c ≤ Real.exp (h x) := by
        have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (h x - c)) (Real.exp_pos c).le
        rwa [← Real.exp_add,sub_add_cancel] at this
      refine le_trans (le_of_eq ?_) (sum_le_sum (fun x _ => h₁ x))
      rw [← sum_mul,sum_add_distrib,sum_sub_distrib,hc]
      simp
    · have hne (x : Spin n) : shift d x ≠ x := by
        intro he
        apply hd
        funext i
        have hi := congrFun he i
        cases hdi : d i <;> cases hxi : x i <;> simp_all [shift]
      simp [weighted,iter,seed,hne]
  | succ k ih =>
    rw [weighted_step,weighted_step]
    apply intervalIntegral.integral_mono_on ht
      ((weighted_cont _ _ _ _ _).intervalIntegrable _ _)
      ((weighted_cont _ _ _ _ _).intervalIntegrable _ _)
    intro s hs
    have he i : offset (0 : Spin n → ℝ) (fun _ => c) d i s = fun _ => c := by
      funext x; simp [offset]
    simp only [he]
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (ih (flip i d) _ s hs.1
      ((offset_total V h d i s).trans hc)) hΓ

def spatialMean (V : Spin n → ℝ) := (∑ x, V x) / (2:ℝ)^n

theorem free_lower (g : Couplings n p) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    Real.exp (β * spatialMean (U g)) * Real.cosh (β*Γ)^n ≤ Z β Γ g := by
  rw [← Z_free n p Γ hβ]
  apply hasSum_le _ ((ordered_trace (0 : Couplings n p) hβ hΓ).mul_left _) (ordered_trace g hβ hΓ)
  intro k
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : ∑ x, β * U g x = (2:ℝ)^n * (β * spatialMean (U g)) := by
    unfold spatialMean; rw [← mul_sum]; field_simp
  have hw := weighted_lower (U g) hΓ k (fun _ => false) (fun x => β * U g x)
    β (β * spatialMean (U g)) hβ hc
  have h0 : U (0 : Couplings n p) = 0 := by funext x; simp [U]
  have he (x : Spin n) : shift (fun _ => false) x = x := by funext i; simp [shift]
  simpa only [loopTerm,weighted,h0,Pi.zero_apply,mul_zero,Real.exp_zero,one_mul,he,mul_sum] using hw

theorem potential_mean (x : Spin n) (p : ℕ) : (∫ g, U g x ∂disorder n p) = 0 := by
  have hi (w : Word n p) : Integrable (fun g => g w) (disorder n p) := by
    have h : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable (by simp)
    exact (measurePreserving_eval (fun _ : Word n p => gaussianReal 0 1) w).integrable_comp
      h.aestronglyMeasurable |>.mpr h
  have he (w : Word n p) : (∫ g, g w ∂disorder n p) = 0 := by
    have hm := measurePreserving_eval (fun _ : Word n p => gaussianReal 0 1) w
    have hh := integral_map hm.measurable.aemeasurable (measurable_id.aestronglyMeasurable
      (μ:= (disorder n p).map (Function.eval w)))
    rw [show (disorder n p).map (Function.eval w) = gaussianReal 0 1 from hm.map_eq] at hh
    exact hh.symm.trans integral_id_gaussianReal
  unfold U
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp [integral_const_mul,he]

theorem pressure_free_lower (hn : 0 < n) (p : ℕ) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    Real.log (Real.cosh (β*Γ)) ≤ pressure n p β Γ := by
  have hmean : Integrable (fun g => spatialMean (U g)) (disorder n p) :=
    (integrable_finsetSum univ (fun i _ => U_integrable i)).div_const _
  have he : (∫ g, spatialMean (U g) ∂disorder n p) = 0 := by
    unfold spatialMean
    rw [integral_div,integral_finsetSum _ (fun x _ => U_integrable x)]
    simp [potential_mean]
  have hi := (hmean.const_mul β).add
    (integrable_const ((n : ℝ) * Real.log (Real.cosh (β*Γ))))
  have h := integral_mono hi (log_integrable n p β Γ) (fun g => by
    have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (pow_pos (Real.cosh_pos _) n))
      (free_lower g hβ hΓ)
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (Real.cosh_pos _) n).ne',
      Real.log_exp,Real.log_pow] at hh
    exact hh)
  simp only [Pi.add_apply] at h
  rw [integral_add (hmean.const_mul β) (integrable_const _),integral_const_mul,he] at h
  unfold pressure
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa using h
end Paper3
