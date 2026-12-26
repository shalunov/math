import IU931Forward
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Limits of rays through successively smaller orbit neighborhoods. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Filter MeasureTheory Topology

universe u w

variable {G : Type w} [Group G] [MetricSpace G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X]
    [ContinuousSMul G X]

theorem same_ray_limit {s t : ℕ → X} {x y : X}
    (sx : Tendsto s atTop (𝓝 x)) (ty : Tendsto t atTop (𝓝 y))
    (step : ∀ n, move (delta G n) (s n) (t n)) : x = y := by
  choose g hg eg using step
  have lim : Tendsto g atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (Metric.mem_ball.mp (hg n)).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have sm : Tendsto (fun n => g n • s n) atTop (𝓝 ((1 : G) • x)) := lim.smul sx
  rw [one_smul] at sm
  exact tendsto_nhds_unique (sm.congr' (Eventually.of_forall eg)) ty

variable [CompleteSpace G]

omit [T2Space X] in
theorem ray_limit (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b) {s : ℕ → X}
    (step : ∀ n, move (delta G n) (s n) (s (n+1))) :
    ∃ y, Tendsto s atTop (𝓝 y) ∧ orbitRel G (s 0) y := by
  choose g hg eg using step
  let p : ℕ → G := Nat.rec 1 (fun n a => g n * a)
  have act (n : ℕ) : p n • s 0 = s n := by
    induction n with
    | zero => exact one_smul G _
    | succ n ih =>
      change (g n * p n) • s 0 = _
      rw [mul_smul, ih, eg]
  have hc : CauchySeq p := by
    apply cauchySeq_of_le_geometric (1/2) 1 (by norm_num)
    intro n
    change dist (p n) (g n * p n) ≤ 1 * (1/2 : ℝ)^n
    rw [one_mul, dist_comm]
    calc
      dist (g n * p n) (p n) = dist (g n * p n) (1 * p n) := by rw [one_mul]
      _ = dist (g n) 1 := ri _ _ _
      _ ≤ (1/2 : ℝ)^n := (Metric.mem_ball.mp (hg n)).le
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have lim : Tendsto (fun n => p n • s 0) atTop (𝓝 (a • s 0)) :=
    ha.smul tendsto_const_nhds
  exact ⟨_,lim.congr' (Eventually.of_forall act),a,rfl⟩

omit [T2Space X] in
theorem measurable_ray_limit [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b)
    {z : ℕ → X → X} (mz : ∀ n, Measurable (z n))
    (ez : ∀ n x, orbitRel G x (z n x)) {A : Set X} (ma : MeasurableSet A)
    (steps : ∀ x ∈ A, ∀ n, move (delta G n) (z n x) (z (n+1) x)) :
    ∃ p : X → X, Measurable p ∧ (∀ x, orbitRel G x (p x)) ∧
      ∀ x ∈ A, Tendsto (fun n => z n x) atTop (𝓝 (p x)) := by
  classical
  let s (n : ℕ) (x : X) := if x ∈ A then z n x else x
  have aux (x : X) : ∃ y, Tendsto (fun n => s n x) atTop (𝓝 y) ∧ orbitRel G x y := by
    by_cases h : x ∈ A
    · obtain ⟨y,hy,ey⟩ := ray_limit ri (s := fun n => z n x) (steps x h)
      exact ⟨y,by simpa only [s, ite_eq_left h] using hy, (orbitRel G).trans (ez 0 x) ey⟩
    · exact ⟨x, by simp only [s, ite_eq_right h]; exact tendsto_const_nhds, (orbitRel G).refl x⟩
  choose p hp ep using aux
  have ms (n : ℕ) : Measurable (s n) := Measurable.ite ma (mz n) measurable_id
  refine ⟨p, measurable_of_tendsto_metrizable ms (tendsto_pi_nhds.mpr hp), ep, ?_⟩
  intro x hx
  simpa only [s, ite_eq_left hx] using hp x

end InvariantsUniversality.ProductsAndOrbit931
