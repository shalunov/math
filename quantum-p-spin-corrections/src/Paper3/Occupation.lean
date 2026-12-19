module

public import Paper3.Product
@[expose] public section

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace Paper3
variable {n p : ℕ}

theorem measurable_value : Measurable (fun z : Loop × ℝ => value z.1 z.2) := by
  let f (z : Loop × ℝ) (k : ℕ) : ℕ :=
    ∑ j ∈ range (2*k), if z.1.2.2 j ≤ z.2 then 1 else 0
  have hf : Measurable (fun z : (Loop × ℝ) × ℕ => f z.1 z.2) := by
    apply measurable_from_prod_countable_left
    intro k
    dsimp [f]
    apply Finset.measurable_sum (f:=fun j (z : Loop × ℝ) => if z.1.2.2 j ≤ z.2 then (1:ℕ) else 0)
    intro j _
    exact Measurable.ite (measurableSet_le (measurable_fst.snd.snd.eval) measurable_snd)
      measurable_const measurable_const
  have h : Measurable (fun z : Loop × ℝ => f z z.1.2.1) :=
    hf.comp (measurable_id.prodMk measurable_fst.snd.fst)
  exact (measurable_of_countable (fun u : Bool × ℕ => xor u.1 (decide (u.2 % 2 = 1)))).comp
    (measurable_fst.fst.prodMk h)

theorem measurable_state : Measurable (fun z : (Fin n → Loop) × ℝ => state z.1 z.2) :=
  measurable_pi_iff.mpr fun i => measurable_value.comp (f:=fun z : (Fin n → Loop) × ℝ => (z.1 i,z.2))
    (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

theorem measurable_action (g : Couplings n p) (L : ℝ) : Measurable (action L g) := by
  have h := ((measurable_of_countable (U g)).comp measurable_state).stronglyMeasurable
  exact (h.integral_prod_right' (ν:=volume.restrict (Set.Icc (0:ℝ) L))).measurable

theorem action_bound (g : Couplings n p) (ω : Fin n → Loop) {L : ℝ} (hL : 0 ≤ L) :
    ‖action L g ω‖ ≤ ‖U g‖ * L := by
  have h := norm_integral_le_of_norm_le_const
    (μ:=volume.restrict (Set.Icc (0:ℝ) L)) (f:=fun t => U g (state ω t))
    (Filter.Eventually.of_forall fun t => norm_le_pi_norm (U g) (state ω t))
  simpa [action,Measure.real,Real.volume_Icc,hL] using h

theorem reward_integrable (g : Couplings n p) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    Integrable (fun ω => Real.exp (action L g ω)) (bareN n L Γ) := by
  have : IsFiniteMeasure (bareN n L Γ) := ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  apply Integrable.of_bound (measurable_action g L).exp.aestronglyMeasurable (Real.exp (‖U g‖*L))
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (le_abs_self _).trans (action_bound g ω hL)

def occupation (L : ℝ) (ω : Fin n → Loop) (x : Spin n) : ℝ :=
  ∫ t in Set.Icc (0:ℝ) L, if state ω t = x then (1:ℝ) else 0

theorem occupation_integrable (L : ℝ) (ω : Fin n → Loop) (x : Spin n) :
    Integrable (fun t => if state ω t = x then (1:ℝ) else 0)
      (volume.restrict (Set.Icc (0:ℝ) L)) := by
  have ha : Measurable (fun t : ℝ => state ω t) := by
    refine measurable_pi_iff.mpr ?_
    intro i
    change Measurable (fun t : ℝ => value (ω i) t)
    have hp : Measurable (fun t : ℝ => (ω i, t)) :=
      (measurable_const : Measurable (fun _ : ℝ => ω i)).prodMk measurable_id
    exact measurable_value.comp (f := fun t : ℝ => (ω i, t)) hp
  apply Integrable.of_bound (Measurable.ite (measurableSet_eq_fun ha measurable_const)
    measurable_const measurable_const).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro t; split <;> simp

theorem occupation_total {L : ℝ} (hL : 0 ≤ L) (ω : Fin n → Loop) :
    ∑ x, occupation L ω x = L := by
  unfold occupation
  rw [← integral_finsetSum _ (fun x _ => occupation_integrable L ω x)]
  simp [Measure.real,Real.volume_Icc,hL]

theorem occupation_nonneg (L : ℝ) (ω : Fin n → Loop) (x : Spin n) :
    0 ≤ occupation L ω x := integral_nonneg fun _ => by split <;> norm_num

theorem action_visits (L : ℝ) (g : Couplings n p) (ω : Fin n → Loop) :
    action L g ω = ∑ x, occupation L ω x * U g x := by
  unfold action occupation
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun x _ => (occupation_integrable L ω x).mul_const (U g x))]
  simp [ite_mul]

theorem action_laplace (L s : ℝ) (ω : Fin n → Loop) (p : ℕ) :
    (∫ g, Real.exp (s * action L g ω) ∂disorder n p) =
    Real.exp ((n:ℝ)/4 * s^2 * ∑ x, ∑ y, occupation L ω x * occupation L ω y * overlap x y ^ p) := by
  simp_rw [action_visits, mul_sum, ← mul_assoc]
  rw [visitsLaplace (fun x : Spin n => x) (fun x => s * occupation L ω x) p]
  simp only [mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem action_laplace_bound {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (ω : Fin n → Loop) (p : ℕ) :
    (∫ g, Real.exp (s * action L g ω) ∂disorder n p) ≤
    Real.exp ((n:ℝ)/4 * s^2 * L^2) := by
  have hxy (x y : Spin n) : overlap x y ^ p ≤ 1 := by
    have ho : |overlap x y| ≤ 1 := by
      by_cases hn : n = 0
      · simp [overlap,hn]
      unfold overlap
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),div_le_iff₀ (by positivity)]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hs (i : Fin n) : |spin x i * spin y i| = 1 := by
        unfold spin; split <;> split <;> norm_num
      simp [hs]
    exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ho)
  rw [action_laplace,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ x, ∑ y, occupation L ω x * occupation L ω y := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      exact mul_le_of_le_one_right (mul_nonneg (occupation_nonneg _ _ _) (occupation_nonneg _ _ _))
        (hxy x y)
    _ = L^2 := by simp_rw [← mul_sum,← sum_mul,occupation_total hL]; ring

/-- The next identity to prove. No theorem imports this proposition as a hypothesis. -/
def ProductIdentity : Prop := ∀ (n p : ℕ), 0 < n → 2 ≤ p →
  ∀ (β Γ : ℝ), 0 < β → 0 < Γ → ∀ g : Couplings n p,
    Z β Γ g = productTrace β Γ g
end Paper3
