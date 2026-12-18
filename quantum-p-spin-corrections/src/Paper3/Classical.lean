module

public import Paper3.Comparison
@[expose] public section

noncomputable section
open MeasureTheory Matrix Finset ProbabilityTheory
namespace Paper3
variable {n p : ℕ}

theorem pressure_static_lower (n p : ℕ) {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    pressure n p β 0 ≤ pressure n p β Γ := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact integral_mono (log_integrable _ _ _ _) (log_integrable _ _ _ _)
    fun g => Real.log_le_log (Z_pos _ _ _) (static_le g hβ hΓ)

theorem static_integrable (hn : 0 < n) (p : ℕ) (β : ℝ) :
    Integrable (fun g => Z β 0 g) (disorder n p) := by
  simp_rw [Z_static]
  apply Integrable.div_const
  apply integrable_finsetSum
  intro x _
  exact Integrable.of_integral_ne_zero ((potentialLaplace hn p x β).trans_ne (Real.exp_pos _).ne')

theorem static_first (hn : 0 < n) (p : ℕ) (β : ℝ) :
    (∫ g, Z β 0 g ∂disorder n p) = Real.exp ((n:ℝ) * β^2 / 4) := by
  simp_rw [Z_static]
  rw [integral_div,integral_finsetSum _ (fun x _ =>
    Integrable.of_integral_ne_zero ((potentialLaplace hn p x β).trans_ne (Real.exp_pos _).ne'))]
  simp only [potentialLaplace hn,sum_const,card_univ,card_spin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem subpower {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) : (∑ i ∈ s, f i)^θ ≤ ∑ i ∈ s, f i ^ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hθ.ne']
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hf i) (sum_nonneg (fun j _ => hf j)) hθ.le h1).trans
      (add_le_add le_rfl ih)

theorem static_pointwise (g : Couplings n p) (β : ℝ) {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) :
    Z β 0 g ^ θ ≤ ((2:ℝ)^n / ((2:ℝ)^n)^θ) * Z (θ*β) 0 g := by
  rw [Z_static, Z_static,Real.div_rpow (sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (by positivity)]
  refine (div_le_div_of_nonneg_right
    (subpower univ _ (fun x => (Real.exp_pos (β * U g x)).le) hθ h1) (by positivity)).trans_eq ?_
  simp_rw [← Real.exp_mul,show ∀ x, β * U g x * θ = θ * β * U g x from fun x => by ring]
  field_simp

theorem static_fractional (hn : 0 < n) (p : ℕ) (β : ℝ) {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) :
    (∫ g, Z β 0 g ^ θ ∂disorder n p) ≤
      Real.exp (n * ((1-θ)*Real.log 2 + θ^2*β^2/4)) := by
  let c := (2:ℝ)^n / ((2:ℝ)^n)^θ
  have hi := (static_integrable hn p (θ*β)).const_mul c
  have hl : Integrable (fun g => Z β 0 g ^ θ) (disorder n p) := by
    apply hi.mono'
    · exact ((continuous_Z β 0).rpow_const (fun g => Or.inl (Z_pos _ _ _).ne')).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro g
      rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (Z_pos _ _ _) _)]
      exact static_pointwise g β hθ h1
  refine (integral_mono hl hi (fun g => static_pointwise g β hθ h1)).trans_eq ?_
  rw [integral_const_mul,static_first hn]
  have hp : 0 < (2:ℝ)^n := by positivity
  apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; unfold c; positivity) (Real.exp_pos _)
  unfold c
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_div hp.ne' (by positivity),
    Real.log_rpow hp,Real.log_pow,Real.log_exp,Real.log_exp]
  ring

def a := Real.sqrt (Real.log 2)
def rem (β : ℝ) := if β ≤ 2*a then β^2/4 else β*a - Real.log 2
def cost (β θ : ℝ) := (1/θ - 1)*Real.log 2 + θ*β^2/4

theorem a_pos : 0 < a := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
theorem a_sq : a^2 = Real.log 2 := Real.sq_sqrt (Real.log_nonneg (by norm_num))

theorem rem_min {β : ℝ} (hβ : 0 < β) :
    IsLeast {z : ℝ | ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ z = cost β θ} (rem β) := by
  have ha := a_pos
  have hs := a_sq
  unfold rem
  split
  next hb =>
    constructor
    · exact ⟨1,one_pos,le_rfl,by unfold cost; ring⟩
    · rintro z ⟨θ,ht,h1,rfl⟩
      have h : 0 ≤ (1-θ) * (4*a^2-θ*β^2) := by
        apply mul_nonneg (by linarith)
        have h₂ := mul_le_mul_of_nonneg_right h1 (sq_nonneg β)
        nlinarith [sq_le_sq' (by linarith : -(2*a) ≤ β) hb]
      unfold cost
      rw [← hs]
      field_simp
      nlinarith
  next hb =>
    constructor
    · refine ⟨2*a/β,by positivity,(div_le_iff₀ hβ).mpr (by linarith),?_⟩
      unfold cost; rw [← hs]; field_simp; ring
    · rintro z ⟨θ,ht,h1,rfl⟩
      unfold cost; rw [← hs]; field_simp
      nlinarith [sq_nonneg (θ*β - 2*a)]

theorem pressure_static_upper (hn : 0 < n) (p : ℕ) {β : ℝ} (hβ : 0 < β) :
    pressure n p β 0 ≤ rem β := by
  obtain ⟨θ,ht,h1,hc⟩ := (rem_min hβ).1
  let C := (n:ℝ)*θ*rem β
  have hC : C = (n:ℝ) * ((1-θ)*Real.log 2 + θ^2*β^2/4) := by
    unfold C; rw [hc]; unfold cost; field_simp
  have hfrac := static_fractional hn p β ht h1
  rw [← hC] at hfrac
  have hin : Integrable (fun g => Z β 0 g ^ θ) (disorder n p) := by
    apply ((static_integrable hn p (θ*β)).const_mul ((2:ℝ)^n / ((2:ℝ)^n)^θ)).mono'
    · exact ((continuous_Z β 0).rpow_const (fun g => Or.inl (Z_pos _ _ _).ne')).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro g
      rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (Z_pos _ _ _) _)]
      exact static_pointwise g β ht h1
  have hpoint (g : Couplings n p) :
      θ * Real.log (Z β 0 g) + (1-C) ≤ Z β 0 g ^ θ / Real.exp C := by
    rw [Real.rpow_def_of_pos (Z_pos _ _ _),← Real.exp_sub]
    linarith [Real.add_one_le_exp (Real.log (Z β 0 g) * θ - C)]
  have hi := integral_mono (((log_integrable n p β 0).const_mul θ).add (integrable_const (1-C)))
    (hin.div_const _) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add ((log_integrable n p β 0).const_mul θ) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul,integral_div] at hi
  have hle := hi.trans ((div_le_one (Real.exp_pos C)).mpr hfrac)
  unfold pressure
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  unfold C at hle
  linarith
end Paper3
