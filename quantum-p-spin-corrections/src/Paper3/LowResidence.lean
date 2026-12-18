module

public import Paper3.ClassicalSector
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ u η I : ℝ}
theorem low_action (g : Couplings n p) (hβ : 0 ≤ β) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hp : High.peak g ≤ n*u) (ω : Paths n) (hω : ω ∉ prolonged β t η g) :
    action β g ω ≤ n*(β*t+u*η) := by
  have hr : residence β t g ω ≤ η := le_of_not_ge hω
  rw [action_visits]
  calc
    _ ≤ ∑ x, (occupation β ω x * (n*t) +
        (if high g t x then occupation β ω x else 0) * (n*u)) := by
      apply sum_le_sum
      intro x _
      have ho := occupation_nonneg β ω x
      split
      · exact le_add_of_nonneg_of_le (by positivity)
          (mul_le_mul_of_nonneg_left ((High.below g x).trans hp) ho)
      next h =>
        rw [zero_mul,add_zero]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge h) ho
    _ = β*(n*t)+residence β t g ω*(n*u) := by
      rw [sum_add_distrib,← sum_mul,← sum_mul,occupation_total hβ,residence]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (n:ℝ)*u)]

theorem split_piece (g : Couplings n p) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    {E F : Set (Paths n)} (he : MeasurableSet E) (hf : MeasurableSet F) :
    piece β Γ g E ≤ piece β Γ g F + piece β Γ g (E ∩ Fᶜ) := by
  have hi := reward_integrable g hβ hΓ
  unfold piece
  rw [← setIntegral_union (disjoint_compl_right.mono_right Set.inter_subset_right)
    (he.inter hf.compl) hi.integrableOn hi.integrableOn]
  apply setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => (Real.exp_pos _).le)
  exact ae_of_all _ fun ω hω => or_iff_not_imp_left.mpr fun hn => ⟨hω,hn⟩

theorem low_piece (g : Couplings n p) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hp : High.peak g ≤ n*u) (η : ℝ)
    {E : Set (Paths n)} (he : MeasurableSet E) :
    piece β Γ g (E ∩ (prolonged β t η g)ᶜ) ≤
      (bareN n β Γ).real E * Real.exp (n*(β*t+u*η)) := by
  have := Thermo.bare_fin hβ hΓ
  have : IsFiniteMeasure (bareN n β Γ) := by unfold bareN; infer_instance
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (measureReal_mono (Set.inter_subset_left (t:=(prolonged β t η g)ᶜ)))
    (Real.exp_pos _).le)
  rw [← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono_on (reward_integrable g hβ hΓ).integrableOn
    (integrable_const _).integrableOn (he.inter (prolonged_meas _ _ _ _).compl)
    (fun ω hω => Real.exp_le_exp.mpr (low_action g hβ ht hu hp ω hω.2))

theorem low_mass (g : Couplings n p) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hp : High.peak g ≤ n*u)
    (ht' : β*t ≤ I/4) (hu' : u*η ≤ I/4) (hn : 0 < n)
    (hz : free β Γ-I/4 ≤ sample β Γ g) {E : Set (Paths n)} (he : MeasurableSet E)
    (hf : (bareN n β Γ).real E ≤ Real.exp (n*(free β Γ-I))) :
    mass β Γ g E ≤ mass β Γ g (prolonged β t η g) + Real.exp (-(n*(I/4))) := by
  unfold mass
  refine (div_le_div_of_nonneg_right (split_piece g hβ hΓ he (prolonged_meas β t η g))
    (Z_pos _ _ _).le).trans ?_
  rw [add_div]
  apply add_le_add_right
  apply (div_le_iff₀ (Z_pos _ _ _)).2
  refine (low_piece g hβ hΓ ht hu hp η he).trans
    ((mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans ?_)
  have h := (le_div_iff₀ (by positivity : (0:ℝ)<n)).mp hz
  rw [← Real.exp_add,← Real.exp_log (Z_pos β Γ g),← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg n)]

theorem combine {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n*a))+Real.exp (-(n*b)) ≤
      Real.exp (-(n*(min a b/2))) := by
  let c := min a b/2
  have hc : 0 < c := half_pos (lt_min ha hb)
  filter_upwards [(decay hc).eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hn
  have hh (z : ℝ) (hz : min a b ≤ z) : Real.exp (-(n*z)) ≤
      Real.exp (-(n*c))*Real.exp (-(n*c)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold c
    linarith [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg n)]
  have := Real.exp_pos (-(n*c))
  exact (add_le_add (hh _ (min_le_left _ _)) (hh _ (min_le_right _ _))).trans
    (show _ ≤ Real.exp (-(n*c)) by nlinarith)

end Paper3.Cut
