import RR.Atoms
open MeasureTheory Set Filter
open scoped Classical Topology
namespace RR.Cube
noncomputable section

def distance (z x : Point) := ⨆ i : ℕ, |(x i).val - (z i).val| / 2^i
def ball (z : Point) (d : ℝ) := {x | distance z x ≤ d}
def bump (z : Point) (j : ℕ) (x : Point) := max 0 (min 1 (2 - 2^j * distance z x))

theorem distance_meas (z : Point) : Measurable (distance z) := by
  apply Measurable.iSup
  intro i
  exact (((continuous_subtype_val.comp (continuous_apply i)).sub
    (continuous_const (y:=(z i).val))).abs.div_const _).measurable

theorem distance_pos {z x : Point} (h : x ≠ z) : 0 < distance z x := by
  have u : ∃ i, (x i).val ≠ (z i).val := by
    by_contra! e
    exact h (funext fun i => Subtype.ext (e i))
  obtain ⟨i,e⟩ := u
  have b : BddAbove (Set.range fun j : ℕ => |(x j).val - (z j).val| / 2^j) := by
    refine ⟨1,?_⟩
    rintro _ ⟨j,rfl⟩
    rw [div_le_iff₀ (by positivity),one_mul]
    refine le_trans (b:=1) ?_ (one_le_pow₀ (by norm_num))
    rw [abs_le]
    have a := (x j).property
    have c := (z j).property
    constructor <;> linarith [a.1,a.2,c.1,c.2]
  exact (div_pos (abs_pos.mpr (sub_ne_zero.mpr e)) (by positivity)).trans_le (le_ciSup b i)

theorem bump_meas (z : Point) (j : ℕ) : Measurable (bump z j) :=
  measurable_const.max (measurable_const.min (measurable_const.sub
    (measurable_const.mul (distance_meas z))))

theorem bump_bound (z : Point) (j : ℕ) (x : Point) : ‖bump z j x‖ ≤ 1 := by
  have h : 0 ≤ bump z j x := le_max_left _ _
  rw [Real.norm_eq_abs,abs_of_nonneg h]
  exact max_le zero_le_one (min_le_left _ _)

variable {μ : Measure Point} [IsProbabilityMeasure μ] {z : Point}

theorem bump_limit (p : μ.real {z} = 0) :
    Tendsto (fun j => ∫ x, bump z j x ∂μ) atTop (𝓝 0) := by
  have h : ∀ᵐ x ∂μ, x ≠ z := by
    rw [ae_iff]
    simpa using ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp p)
  have e : (∫ _ : Point, (0 : ℝ) ∂μ) = 0 := by simp
  conv_rhs => rw [← e]
  apply tendsto_integral_of_dominated_convergence (F:=bump z) (fun _ => 1)
    (fun j => (bump_meas z j).aestronglyMeasurable) (integrable_const 1)
    (fun j => Filter.Eventually.of_forall (bump_bound z j))
  filter_upwards [h] with x hx
  apply tendsto_const_nhds.congr'
  have v := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually
    (eventually_ge_atTop (2/distance z x))
  filter_upwards [v] with j hj
  have u := (div_le_iff₀ (distance_pos hx)).mp hj
  exact (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr u))).symm

theorem ball_bound (μ : Measure Point) [IsProbabilityMeasure μ] (z : Point) (j : ℕ)
    {d : ℝ} (h : d ≤ 1/2^j) : μ.real (ball z d) ≤ ∫ x, bump z j x ∂μ := by
  have m : MeasurableSet (ball z d) := measurableSet_le (distance_meas z) measurable_const
  rw [← integral_indicator_one m]
  apply integral_mono ((integrable_const (1:ℝ)).indicator m)
    ((integrable_const (1:ℝ)).mono' (bump_meas _ _).aestronglyMeasurable
      (Filter.Eventually.of_forall (bump_bound _ _)))
  intro x
  by_cases hx : x ∈ ball z d
  · rw [Set.indicator_of_mem hx]
    have u : distance z x ≤ d := hx
    have w := (le_div_iff₀ (by positivity)).mp (u.trans h)
    exact le_trans (b:=min 1 (2 - 2^j * distance z x)) (le_min le_rfl (by linarith))
      (le_max_right _ _)
  rw [Set.indicator_of_notMem hx]
  exact le_max_left _ _

def high (z : Point) (j : ℕ) : List (Measure Point) → ℝ
  | [] => 0
  | u :: l => max (∫ x, bump z j x ∂u) (high z j l)

def term (z : Point) (L : List (Measure Point)) (τ : ℝ) (j : ℕ) :=
  max 0 (τ - high z j L) / 2 / 2^(2*j)

def radius (z : Point) (L : List (Measure Point)) (τ : ℝ) := ∑' j, term z L τ j

theorem high_nonneg (z : Point) (j : ℕ) (L : List (Measure Point)) : 0 ≤ high z j L := by
  induction L with
  | nil => exact le_rfl
  | cons u l ih => exact ih.trans (le_max_right _ _)

theorem high_le (z : Point) (j : ℕ) {L : List (Measure Point)} {u : Measure Point}
    (h : u ∈ L) : (∫ x, bump z j x ∂u) ≤ high z j L := by
  induction L with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|v
    · exact le_max_left _ _
    exact (ih v).trans (le_max_right _ _)

theorem high_limit (L : List (Measure Point))
    (h : ∀ u ∈ L, IsProbabilityMeasure u ∧ u.real {z} = 0) :
    Tendsto (fun j => high z j L) atTop (𝓝 0) := by
  induction L with
  | nil => exact tendsto_const_nhds
  | cons a l ih =>
    obtain ⟨ha,pa⟩ := h a (by simp)
    have t := (bump_limit pa).max (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [max_self] at t
    exact t

theorem term_nonneg (z : Point) (L : List (Measure Point)) (τ : ℝ) (j : ℕ) :
    0 ≤ term z L τ j := by unfold term; positivity

theorem term_le (z : Point) (L : List (Measure Point)) {τ : ℝ} (u : τ ≤ 1) (j : ℕ) :
    term z L τ j ≤ 1/2/2^j := by
  have a : max 0 (τ - high z j L) ≤ 1 := max_le zero_le_one (by linarith [high_nonneg z j L])
  unfold term
  calc
    _ ≤ (1:ℝ)/2/2^(2*j) := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right a (by norm_num)) (by positivity)
    _ ≤ (1:ℝ)/2/2^j := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

theorem term_sum (z : Point) (L : List (Measure Point)) {τ : ℝ} (u : τ ≤ 1) :
    Summable (term z L τ) :=
  Summable.of_nonneg_of_le (term_nonneg _ _ _) (term_le _ _ u) (summable_geometric_two' 1)

theorem tail (z : Point) (L : List (Measure Point)) {τ : ℝ} (u : τ ≤ 1) (j : ℕ) :
    radius z L τ ≤ (∑ i ∈ Finset.range j, term z L τ i) + 1/2^j := by
  rw [radius,← (term_sum z L u).sum_add_tsum_nat_add j]
  apply add_le_add_right
  rw [← tsum_geometric_two' (1/2^j)]
  apply Summable.tsum_le_tsum _ ((summable_nat_add_iff j).mpr (term_sum z L u))
    (summable_geometric_two' _)
  intro i
  refine (term_le z L u (i+j)).trans (le_of_eq ?_)
  rw [pow_add]
  ring

theorem radius_spec (L : List (Measure Point)) {τ : ℝ} (p : 0 < τ) (u : τ ≤ 1)
    (h : ∀ v ∈ L, IsProbabilityMeasure v ∧ v.real {z} = 0) :
    0 < radius z L τ ∧ radius z L τ ≤ 1 ∧
      ∀ v ∈ L, v.real (ball z (radius z L τ)) < τ := by
  have ex := ((high_limit L h).eventually (gt_mem_nhds p)).exists
  let j := Nat.find ex
  have g : high z j L < τ := Nat.find_spec ex
  have b : radius z L τ ≤ 1/2^j := by
    have a := tail z L u j
    rw [Finset.sum_eq_zero,zero_add] at a
    · exact a
    intro i hi
    have w : ¬ high z i L < τ := Nat.find_min ex (Finset.mem_range.mp hi)
    simp [term,max_eq_left (sub_nonpos.mpr (le_of_not_gt w))]
  have v : 0 < term z L τ j := by
    unfold term
    have l := sub_pos.mpr g
    positivity
  refine ⟨v.trans_le ((term_sum z L u).le_tsum j (fun _ _ => term_nonneg _ _ _ _)),
    b.trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num))),fun w hw => ?_⟩
  have := (h w hw).1
  exact ((ball_bound w z j b).trans (high_le _ _ hw)).trans_lt g

end
end RR.Cube
