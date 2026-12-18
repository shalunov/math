module

public import Paper3.Residence
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ s b : ℝ}
def active (ω : Paths n) := #{i | 0 < (ω i).2.1}
def mobile (n : ℕ) (b : ℝ) := {ω : Paths n | n*b ≤ (active ω:ℝ)}
theorem active_meas (n : ℕ) : Measurable (active (n:=n)) := by
  change Measurable (fun ω : Paths n => active ω)
  simp only [active,card_filter]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i).snd.fst)
    measurable_const measurable_const

theorem mobile_meas (n : ℕ) (b : ℝ) : MeasurableSet (mobile n b) :=
  measurableSet_le measurable_const ((measurable_of_countable (fun i : ℕ => (i:ℝ))).comp (active_meas n))

theorem active_le (ω : Paths n) : 2*active ω ≤ jumps ω := by
  rw [active,card_filter,jumps]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro i _
  split <;> omega

theorem piece_sum (g : Couplings n p) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    {E : Set (Paths n)} (he : MeasurableSet E) :
    HasSum (fun j : ℕ => piece β Γ g (sector n j ∩ E)) (piece β Γ g E) := by
  let S := fun j => sector n j ∩ E
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj =>
      hij (Eq.trans (show jumps ω = i from hi.1).symm hj.1)
  have hu : ⋃ j, S j = E := by
    ext ω
    exact ⟨fun h => (Set.mem_iUnion.mp h).elim fun _ hh => hh.2,
      fun h => Set.mem_iUnion.mpr ⟨jumps ω,rfl,h⟩⟩
  have hh := hasSum_integral_iUnion (s:=S) (fun j => (measurable_sector n j).inter he)
    hd (reward_integrable g hβ hΓ).integrableOn
  rw [hu] at hh
  exact hh

theorem sector_tilt (g : Couplings n p) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (s : ℝ) (j : ℕ) :
    productTerm β (Γ*Real.exp s) g j = Real.exp (j*s)*productTerm β Γ g j := by
  rw [product_coefficient g j hβ (by positivity),product_coefficient g j hβ hΓ,
    Real.exp_nat_mul,mul_pow]
  ring

theorem mobile_sector (g : Couplings n p) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hs : 0 ≤ s)
    (b : ℝ) (j : ℕ) :
    Real.exp (n*(2*s*b))*piece β Γ g (sector n j ∩ mobile n b) ≤
      productTerm β (Γ*Real.exp s) g j := by
  rw [sector_tilt g hβ hΓ]
  have hi := reward_integrable g hβ hΓ
  have hj : 0 ≤ productTerm β Γ g j := integral_nonneg fun _ => (Real.exp_pos _).le
  by_cases he : (sector n j ∩ mobile n b).Nonempty
  · obtain ⟨ω,h₁,h₂⟩ := he
    change jumps ω = j at h₁
    change n*b ≤ (active ω:ℝ) at h₂
    have hh : 2*(active ω:ℝ) ≤ j := by exact_mod_cast (active_le ω).trans_eq h₁
    apply mul_le_mul _ _ (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    · rw [Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left h₂ hs,mul_le_mul_of_nonneg_left hh hs]
    exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (ae_of_all _ fun _ h => h.1)
  rw [Set.not_nonempty_iff_eq_empty.mp he,piece,setIntegral_empty,mul_zero]
  exact mul_nonneg (Real.exp_pos _).le hj

theorem activity_bound (g : Couplings n p) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (hs : 0 ≤ s) (b : ℝ) :
    mass β Γ g (mobile n b) ≤ Real.exp (-(n*(2*s*b)))*Z β (Γ*Real.exp s) g/Z β Γ g := by
  have hh := hasSum_le (mobile_sector g hβ hΓ hs b)
    ((piece_sum g hβ hΓ (mobile_meas n b)).mul_left _) (product_decomposition g hβ (by positivity))
  rw [productTrace,← feynman_kac g hβ (by positivity)] at hh
  apply div_le_div_of_nonneg_right _ (Z_pos _ _ _).le
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hh
end Paper3.Cut
