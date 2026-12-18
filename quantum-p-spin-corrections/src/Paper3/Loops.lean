module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.Dyson
@[expose] public section

noncomputable section
open MeasureTheory Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace Paper3
variable {n p : ℕ} {V : Spin n → ℝ} {Γ : ℝ}

def iter (V : Spin n → ℝ) (Γ : ℝ) (F : KernelCol n) : ℕ → KernelCol n
| 0 => F
| k+1 => nextJump V Γ (iter V Γ F k)

theorem iter_cont {F : KernelCol n} (hF : ∀ x, Continuous (F x)) (k : ℕ) :
    ∀ x, Continuous (iter V Γ F k x) := by
  induction k with
  | zero => exact hF
  | succ k ih => exact next_cont V Γ ih

theorem iter_add {F G : KernelCol n} (hf : ∀ x, Continuous (F x))
    (hg : ∀ x, Continuous (G x)) (k : ℕ) :
    iter V Γ (F+G) k = iter V Γ F k + iter V Γ G k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iter, ih]
    funext x t
    simp only [Pi.add_apply,nextJump,mul_add,sum_add_distrib]
    exact intervalIntegral.integral_add
      ((integrand_cont _ _ _ (iter_cont hf k)).intervalIntegrable _ _)
      ((integrand_cont _ _ _ (iter_cont hg k)).intervalIntegrable _ _)

theorem iter_shift (F : KernelCol n) (k : ℕ) :
    iter V Γ (nextJump V Γ F) k = iter V Γ F (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, ih]

theorem iter_estimate {T B C : ℝ} (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : ∀ x i, ∀ t ∈ Set.Icc (0:ℝ) T, ‖edge V Γ x i t‖ ≤ C)
    {F : KernelCol n} (hb : ∀ x, ∀ t ∈ Set.Icc (0:ℝ) T, ‖F x t‖ ≤ B)
    (k : ℕ) (x : Spin n) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) T) :
    ‖iter V Γ F k x t‖ ≤ B * ((n:ℝ)*C)^k / k.factorial * t^k := by
  induction k generalizing x t with
  | zero => simpa [iter] using hb x t ht
  | succ k ih =>
    let D := B * ((n:ℝ)*C)^k / k.factorial
    simp only [iter,nextJump]
    have h : ∀ s ∈ Set.Ioc (0:ℝ) t,
        ‖∑ i, edge V Γ x i s * iter V Γ F k (flip i x) s‖ ≤ ((n:ℝ)*C*D)*s^k := by
      intro s hs
      have hsT : s ∈ Set.Icc (0:ℝ) T := ⟨hs.1.le,hs.2.trans ht.2⟩
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin n, C * (D * s^k) := by
          apply sum_le_sum
          intro i _
          rw [norm_mul]
          exact mul_le_mul (hc _ _ s hsT) (ih _ s hsT) (norm_nonneg _) hC
        _ = _ := by simp; ring
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall h) (by exact (continuous_const.mul (continuous_id'.pow k)).intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    unfold D
    rw [Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ ((n:ℝ)*C)]
    exact le_of_eq (by simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring)

theorem iter_vanish {F : KernelCol n} (hf : ∀ x, Continuous (F x))
    (x : Spin n) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun k => iter V Γ F k x T) atTop (𝓝 0) := by
  have hc : Continuous (fun t => fun z : Spin n => fun i => edge V Γ z i t) :=
    continuous_pi fun z => continuous_pi fun i => edge_cont V Γ z i
  have hb : Continuous (fun t => fun z => F z t) := continuous_pi hf
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) T) hc.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) T) hb.continuousOn
  have ec (z : Spin n) (i : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) T) :
      ‖edge V Γ z i s‖ ≤ |C| :=
    (norm_le_pi_norm (fun j => edge V Γ z j s) i).trans
      ((norm_le_pi_norm (fun w j => edge V Γ w j s) z).trans ((hC s hs).trans (le_abs_self _)))
  have ef (z : Spin n) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) T) : ‖F z s‖ ≤ |B| :=
    (norm_le_pi_norm (fun w => F w s) z).trans ((hB s hs).trans (le_abs_self _))
  have hz := ((Real.summable_pow_div_factorial ((n:ℝ)*|C| * T)).tendsto_atTop_zero).const_mul |B|
  rw [mul_zero] at hz
  apply squeeze_zero_norm (fun k => ?_) hz
  simpa only [mul_pow,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
    iter_estimate (abs_nonneg _) (abs_nonneg _) ec ef k x T ⟨hT,le_rfl⟩

theorem iter_split (Γ : ℝ) (g : Couplings n p) (y : Spin n) (k : ℕ) :
    tilted Γ g y = (∑ j ∈ range k, iter (U g) Γ (seed y) j) +
       iter (U g) Γ (tilted Γ g y) k := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    have h := congrArg (fun F => iter (U g) Γ F k) (duhamel Γ g y)
    rw [iter_add (F:=seed y) (fun _ => continuous_const) (next_cont (U g) Γ (tilted_cont Γ g y)),iter_shift] at h
    rw [sum_range_succ, add_assoc, ← h]
    exact ih

/-- Exactly k flips with ordered integration times, read backwards from T. -/
def loopTerm (V : Spin n → ℝ) (Γ T : ℝ) (x y : Spin n) (k : ℕ) : ℝ :=
  Real.exp (T * V x) * iter V Γ (seed y) k x T

theorem iter_nonneg (V : Spin n → ℝ) (hΓ : 0 ≤ Γ) (y : Spin n) (k : ℕ)
    (x : Spin n) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ iter V Γ (seed y) k x t := by
  induction k generalizing x t with
  | zero => simp only [iter,seed]; split <;> norm_num
  | succ k ih =>
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg hΓ (Real.exp_pos _).le) (ih _ hs.1)

theorem ordered_kernel (g : Couplings n p) {T : ℝ} (hT : 0 ≤ T) (hΓ : 0 ≤ Γ)
    (x y : Spin n) :
    HasSum (loopTerm (U g) Γ T x y) (exp (gibbs T Γ g) x y) := by
  have hs : HasSum (fun k => iter (U g) Γ (seed y) k x T) (tilted Γ g y x T) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun k => iter_nonneg _ hΓ _ k x hT) _).mpr
    have ht := (tendsto_const_nhds (x := tilted Γ g y x T)).sub
      (iter_vanish (V:=U g) (Γ:=Γ) (tilted_cont Γ g y) x hT)
    rw [sub_zero] at ht
    refine ht.congr' (Eventually.of_forall fun k => ?_)
    have hk := congrArg (fun F : KernelCol n => F x T) (iter_split Γ g y k)
    simp only [Pi.add_apply,Finset.sum_apply] at hk
    exact sub_eq_of_eq_add hk
  have hp := hs.mul_left (Real.exp (T * U g x))
  unfold tilted at hp
  rw [← mul_assoc, ← Real.exp_add, neg_mul,add_neg_cancel,Real.exp_zero,one_mul] at hp
  exact hp

theorem ordered_trace (g : Couplings n p) {T : ℝ} (hT : 0 ≤ T) (hΓ : 0 ≤ Γ) :
    HasSum (fun k => (∑ x : Spin n, loopTerm (U g) Γ T x x k) / (2:ℝ)^n)
      (Z T Γ g) := by
  exact (hasSum_sum fun x (_ : x ∈ (univ : Finset (Spin n))) => ordered_kernel g hT hΓ x x).div_const _
end Paper3
