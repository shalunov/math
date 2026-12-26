import IU931FanLocal

/-! The two uniform estimates on the fan. Nearby movers control changes
to a common prefix. Dense real thresholds control changes to a common tail. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Filter TopologicalSpace

universe u w

theorem fan_uniform {a : ℕ → ℕ} {G : Type w} [Group G] [MetricSpace G]
    {X : Type u} [MulAction G X]
    (li : ∀ g b c : G, dist (g * b) (g * c) = dist b c)
    (ri : ∀ g b c : G, dist (b * g) (c * g) = dist b c)
    (ψ : Fan a → X)
    (test : ∀ n (b c d e : Fan a),
      (∀ j < n, b j = c j) → (∀ j < n, d j = e j) →
      (∀ j ≥ n, b j = d j) → (∀ j ≥ n, c j = e j) →
      gapTest G n (ψ b) (ψ d) (ψ c) (ψ e)) :
    (∀ r : ℝ, 0 < r → ∃ N, ∀ n ≥ N, ∀ b c d e : Fan a,
      (∀ j < n, b j = c j) → (∀ j < n, d j = e j) →
      (∀ j ≥ n, b j = d j) → (∀ j ≥ n, c j = e j) →
      transportDist G (ψ b) (ψ c) < ENNReal.ofReal (r/2) →
      transportDist G (ψ d) (ψ e) < ENNReal.ofReal r) ∧
    (∀ r : ℝ, 0 < r → ∃ N, ∀ n ≥ N, ∀ b c d e : Fan a,
      (∀ j ≥ n, b j = c j) → (∀ j ≥ n, d j = e j) →
      (∀ j < n, b j = d j) → (∀ j < n, c j = e j) →
      transportDist G (ψ b) (ψ c) < ENNReal.ofReal (r/2) →
      transportDist G (ψ d) (ψ e) < ENNReal.ofReal r) := by
  constructor
  · intro r hr
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
      (by norm_num) (by norm_num)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_lt_const (half_pos hr))
    refine ⟨N,?_⟩
    intro n hn b c d e bc de bd ce small
    obtain ⟨g,h,eg,eh,near⟩ := (test n b c d e bc de bd ce).1
    obtain ⟨t,ht,et⟩ := (transport_lt (half_pos hr)).mp small
    refine (transport_lt hr).mpr ⟨h * t * g⁻¹, Metric.mem_ball.mpr ?_, ?_⟩
    · calc
        dist (h * t * g⁻¹) 1 = dist (h * t) g := by
          rw [← ri g, inv_mul_cancel_right, one_mul]
        _ ≤ dist (h * t) h + dist g h := dist_triangle_right _ _ _
        _ = dist t 1 + dist g h := by rw [← li h t 1, mul_one]
        _ < r/2 + r/2 := add_lt_add (Metric.mem_ball.mp ht) (near.trans (hN n hn))
        _ = r := add_halves r
    · rw [← eg, mul_smul, inv_smul_smul, mul_smul, et, eh]
  · intro r hr
    obtain ⟨j,lo,hi⟩ := (denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (half_lt_self hr))
    refine ⟨j,?_⟩
    intro n hn b c d e bc de bd ce small
    have cut := (test n b d c e bd ce bc de).2 j hn
    exact (cut (small.trans_le (ENNReal.ofReal_le_ofReal lo.le))).trans_le
      (ENNReal.ofReal_le_ofReal hi.le)

end InvariantsUniversality.ProductsAndOrbit931
