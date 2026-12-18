module

public import Mathlib.Analysis.Matrix.Normed
public import Paper3.Loops
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
@[expose] public section

noncomputable section
open MeasureTheory Matrix Finset NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
namespace Paper3
variable {n p : ℕ}
def oneSite (Γ : ℝ) (a b : Bool) (t : ℝ) : ℝ :=
  if a = b then Real.cosh (t*Γ) else Real.sinh (t*Γ)
def freeCol (Γ : ℝ) (y : Spin n) : KernelCol n :=
  fun x t => ∏ i, oneSite Γ (x i) (y i) t

theorem oneSite_deriv (Γ : ℝ) (a b : Bool) (s : ℝ) :
    HasDerivAt (oneSite Γ a b) (Γ * oneSite Γ (!a) b s) s := by
  have hs := (Real.hasDerivAt_sinh (s*Γ)).comp s ((hasDerivAt_id' s).mul_const Γ)
  have hc := (Real.hasDerivAt_cosh (s*Γ)).comp s ((hasDerivAt_id' s).mul_const Γ)
  unfold oneSite
  cases a <;> cases b <;> simp <;>
    first | simpa [Function.comp_def,mul_comm] using hs | simpa [Function.comp_def,mul_comm] using hc

theorem free_deriv (Γ : ℝ) (x y : Spin n) (s : ℝ) :
    HasDerivAt (freeCol Γ y x)
      (∑ i, edge (0 : Spin n → ℝ) Γ x i s * freeCol Γ y (flip i x) s) s := by
  have hd := HasDerivAt.fun_finsetProd (u:=univ) (f:=fun i => oneSite Γ (x i) (y i))
    (fun i _ => oneSite_deriv Γ (x i) (y i) s)
  convert! hd using 1
  apply sum_congr rfl
  intro i _
  simp only [edge,Pi.zero_apply,sub_zero,mul_zero,Real.exp_zero,mul_one,freeCol,smul_eq_mul]
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have h : ∏ j ∈ univ.erase i, oneSite Γ (flip i x j) (y j) s =
      ∏ j ∈ univ.erase i, oneSite Γ (x j) (y j) s := by
    apply prod_congr rfl
    intro j hj
    simp [flip,(mem_erase.mp hj).1]
  rw [h]
  simp only [flip,if_true]
  ring

theorem free_cont (Γ : ℝ) (y x : Spin n) : Continuous (freeCol Γ y x) :=
  continuous_iff_continuousAt.mpr fun t => (free_deriv Γ x y t).continuousAt

theorem free_zero (Γ : ℝ) (y x : Spin n) : freeCol Γ y x 0 = seed y x 0 := by
  by_cases he : x = y
  · subst x; simp [freeCol,oneSite,seed]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    simp only [freeCol, seed,if_neg he]
    exact prod_eq_zero (mem_univ i) (by simp [oneSite,hi])

theorem free_fixed (Γ : ℝ) (y : Spin n) :
    freeCol Γ y = seed y + nextJump 0 Γ (freeCol Γ y) := by
  funext x t
  simp only [Pi.add_apply,nextJump]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => free_deriv Γ x y s)
    ((integrand_cont _ _ _ (free_cont Γ y)).intervalIntegrable _ _),free_zero]
  simp [seed]

theorem fixed_unique {V : Spin n → ℝ} {Γ : ℝ} {y : Spin n} {F G : KernelCol n}
    (hf : ∀ x, Continuous (F x)) (hg : ∀ x, Continuous (G x))
    (ef : F = seed y + nextJump V Γ F) (eg : G = seed y + nextJump V Γ G)
    (x : Spin n) {t : ℝ} (ht : 0 ≤ t) : F x t = G x t := by
  have hh (k : ℕ) : F + iter V Γ G k = G + iter V Γ F k := by
    induction k with
    | zero => exact add_comm _ _
    | succ k ih =>
      have ha := congrArg (fun B => iter V Γ B k) ef
      have hb := congrArg (fun B => iter V Γ B k) eg
      rw [iter_add (F:=seed y) (fun _ => continuous_const) (next_cont V Γ hf),iter_shift] at ha
      rw [iter_add (F:=seed y) (fun _ => continuous_const) (next_cont V Γ hg),iter_shift] at hb
      rw [ha,hb,add_left_comm F,add_left_comm G] at ih
      exact add_left_cancel ih
  have h₁ := (iter_vanish (V:=V) (Γ:=Γ) hg x ht).const_add (F x t)
  have h₂ := (iter_vanish (V:=V) (Γ:=Γ) hf x ht).const_add (G x t)
  simp only [add_zero] at h₁ h₂
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun k =>
    congrArg (fun b : KernelCol n => b x t) (hh k))) h₂

theorem free_kernel (p : ℕ) (Γ : ℝ) (x y : Spin n) {t : ℝ} (ht : 0 ≤ t) :
    exp (gibbs t Γ (0 : Couplings n p)) x y =
      ∏ i, oneSite Γ (x i) (y i) t := by
  have h0 : U (0 : Couplings n p) = 0 := by funext x; simp [U]
  have h := duhamel Γ (0 : Couplings n p) y
  rw [h0] at h
  have e := fixed_unique (tilted_cont _ _ _) (free_cont _ _) h (free_fixed _ _) x ht
  simpa [tilted,h0,freeCol] using e

theorem Z_free (n p : ℕ) (Γ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Z t Γ (0 : Couplings n p) = Real.cosh (t * Γ)^n := by
  simp only [Z,Matrix.trace,diag_apply,free_kernel p Γ _ _ ht,oneSite,if_true,prod_const,
    card_univ,Fintype.card_fin,sum_const,card_spin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem static_le (g : Couplings n p) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    Z β 0 g ≤ Z β Γ g := by
  rw [Z_static]
  unfold Z
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have hs := ordered_kernel g hβ hΓ x x
  have hne (i : ℕ) : 0 ≤ loopTerm (U g) Γ β x x i :=
    mul_nonneg (Real.exp_pos _).le (iter_nonneg _ hΓ _ i _ hβ)
  have h := (hs.summable.le_tsum 0 (fun i _ => hne i)).trans_eq hs.tsum_eq
  simpa [loopTerm,iter,seed] using h
end Paper3
