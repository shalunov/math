module

public import Paper3.PotentialLoops
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ s η : ℝ}
def piece (β Γ : ℝ) (g : Couplings n p) (E : Set (Paths n)) :=
  ∫ ω in E, Real.exp (action β g ω) ∂bareN n β Γ
def mass (β Γ : ℝ) (g : Couplings n p) (E : Set (Paths n)) := piece β Γ g E / Z β Γ g
def residence (β t : ℝ) (g : Couplings n p) (ω : Paths n) :=
  ∑ x, if high g t x then occupation β ω x else 0
def prolonged (β t η : ℝ) (g : Couplings n p) := {ω | η ≤ residence β t g ω}

theorem residence_meas (β t : ℝ) (g : Couplings n p) : Measurable (residence β t g) := by
  apply Finset.measurable_sum
  intro x _
  by_cases hx : high g t x
  · simp only [if_pos hx];exact occ_meas β x
  simp only [if_neg hx]; exact measurable_const

theorem prolonged_meas (β t η : ℝ) (g : Couplings n p) : MeasurableSet (prolonged β t η g) :=
  measurableSet_le measurable_const (residence_meas _ _ _)

theorem residence_action (β t s : ℝ) (g : Couplings n p) (ω : Paths n) :
    actionV β (reward g t s) ω = action β g ω + s*n*residence β t g ω := by
  rw [action_visitsV,action_visits,residence,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold reward
  split <;> ring

theorem reward_path (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (t s : ℝ) (g : Couplings n p) :
    Zs β Γ t s g = ∫ ω, Real.exp (action β g ω+s*n*residence β t g ω) ∂bareN n β Γ := by
  rw [Zs,fk _ hβ hΓ]
  simp_rw [residence_action]

theorem residence_bound (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hs : 0 ≤ s) (t η : ℝ) (g : Couplings n p) :
    mass β Γ g (prolonged β t η g) ≤ Real.exp (-(n*(s*η)))*Zs β Γ t s g/Z β Γ g := by
  unfold mass piece
  apply div_le_div_of_nonneg_right _ (Z_pos _ _ _).le
  rw [Zs,fk _ hβ hΓ,← integral_const_mul]
  have hi := (reward_integrableV (reward g t s) hβ hΓ).const_mul (Real.exp (-(n*(s*η))))
  apply le_trans _ (setIntegral_le_integral (s:=prolonged β t η g) hi
    (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  apply setIntegral_mono_on (reward_integrable g hβ hΓ).integrableOn hi.integrableOn
    (prolonged_meas _ _ _ _)
  intro ω hω
  rw [← Real.exp_add,residence_action,Real.exp_le_exp]
  have hh : η ≤ residence β t g ω := hω
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ s*n)]

theorem ratio_exact (hn : 0 < n) {z w : ℝ} (hz : 0 < z) (hw : 0 < w) (u : ℝ) :
    Real.exp (-(n*u))*z/w = Real.exp (n*(Real.log z/n-Real.log w/n-u)) := by
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity : (n:ℝ)≠0),
    mul_div_cancel₀ _ (by positivity : (n:ℝ)≠0),sub_eq_add_neg (Real.log z-Real.log w),
    Real.exp_add,Real.exp_sub,Real.exp_log hz,Real.exp_log hw]
  ring

theorem mass_partition (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (g : Couplings n p)
    {E : Set (Paths n)} (he : MeasurableSet E) :
    piece β Γ g E + piece β Γ g Eᶜ = Z β Γ g := by
  unfold piece
  rw [← setIntegral_union disjoint_compl_right he.compl (reward_integrable g hβ hΓ).integrableOn
    (reward_integrable g hβ hΓ).integrableOn,Set.union_compl_self,setIntegral_univ,feynman_kac g hβ hΓ]
end Paper3.Cut
