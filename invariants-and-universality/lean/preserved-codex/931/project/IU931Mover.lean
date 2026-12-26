import IU931Forward

/-! Transport of local move bounds under a pair of nearby group elements,
as used in Grebík §7. -/

namespace InvariantsUniversality.ProductsAndOrbit931

universe u w
variable {G : Type w} [Group G] [MetricSpace G]

theorem delta_mono {m n : ℕ} (h : m ≤ n) : delta G n ⊆ delta G m :=
  Metric.ball_subset_ball (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)

variable {X : Type u} [MulAction G X]

private theorem translated_move
    (li : ∀ g a b : G, dist (g * a) (g * b) = dist a b)
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {x y : X} {a b : G} {j : ℕ} (step : move (delta G (j + 1)) x y)
    (near : dist a b < (1 / 2 : ℝ) ^ (j + 1)) :
    move (delta G j) (a • x) (b • y) := by
  obtain ⟨g, hg, rfl⟩ := step
  refine ⟨b * g * a⁻¹, Metric.mem_ball.mpr ?_, ?_⟩
  · calc
      dist (b * g * a⁻¹) 1 = dist (b * g) a := by
        rw [← ri a, inv_mul_cancel_right, one_mul]
      _ ≤ dist (b * g) b + dist a b := dist_triangle_right _ _ _
      _ = dist g 1 + dist a b := by rw [← li b g 1, mul_one]
      _ < (1 / 2 : ℝ) ^ (j + 1) + (1 / 2 : ℝ) ^ (j + 1) :=
        add_lt_add (Metric.mem_ball.mp hg) near
      _ = (1 / 2 : ℝ) ^ j := by rw [pow_succ, ← mul_add]; norm_num
  · rw [mul_smul, inv_smul_smul, mul_smul]

theorem transfer_move
    (li : ∀ g a b : G, dist (g * a) (g * b) = dist a b)
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {x y u v : X} {l h s t : ℕ} (sl : s + 1 ≤ l) (ht : h + 1 ≤ t)
    (edge : move (delta G l) x y ∧ ¬ move (delta G h) x y)
    (near : ∃ a b : G, a • x = u ∧ b • y = v ∧ dist a b < (1 / 2 : ℝ) ^ (max l h + 1)) :
    move (delta G s) u v ∧ ¬ move (delta G t) u v := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := near
  have bound (j : ℕ) (hj : j ≤ max l h) : dist a b < (1 / 2 : ℝ) ^ (j + 1) :=
    hab.trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ hj))
  constructor
  · obtain ⟨g, hg, he⟩ := edge.1
    exact translated_move li ri ⟨g, delta_mono sl hg, he⟩
      (bound s ((Nat.le_succ s).trans (sl.trans (le_max_left _ _))))
  · rintro ⟨g, hg, he⟩
    have inv : dist a⁻¹ b⁻¹ = dist a b := by
      rw [← ri b, inv_mul_cancel, ← li a, mul_inv_cancel_left, mul_one, dist_comm]
    have rev : dist a⁻¹ b⁻¹ < (1 / 2 : ℝ) ^ (h + 1) :=
      inv.trans_lt (bound h (le_max_right _ _))
    have back := translated_move li ri ⟨g, delta_mono ht hg, he⟩ rev
    rw [inv_smul_smul, inv_smul_smul] at back
    exact edge.2 back

end InvariantsUniversality.ProductsAndOrbit931
