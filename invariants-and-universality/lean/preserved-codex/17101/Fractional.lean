import Linear
import LinearEstimate
import PowerTest

/-!
Approximate small scalar multiples of displacements by actual group
displacements. Compactness of the space of directions is enough. No
exponential or choice of logarithm is required.
-/

namespace IU17101

open Filter Topology

/-- At a sufficiently small positive scale, each observed direction has
arbitrarily small representatives to within the prescribed tolerance. -/
theorem persistent_directions {Q E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (u : Q → E) (p : Q → ℝ) (hu : ∀ z, 0 < p z → ‖u z‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ z, 0 < p z → p z ≤ d → ∀ b : ℝ, 0 < b →
      ∃ y, 0 < p y ∧ p y ≤ b ∧ ‖u y - u z‖ ≤ ε := by
  obtain ⟨T, _, hfin, hcover⟩ :=
    (isCompact_closedBall (0 : E) 1).finite_cover_balls (half_pos hε)
  let hit (c : E) (r : ℝ) := ∃ y, 0 < p y ∧ p y ≤ r ∧ dist (u y) c < ε / 2
  -- A ball missing all directions at some positive scale keeps missing
  -- them at every smaller scale. Take the intersection for finitely many balls.
  have stable : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ c ∈ T, hit c d → ∀ b, 0 < b → hit c b := by
    apply hfin.eventually_all.mpr
    intro c _
    by_cases h : ∀ b, 0 < b → hit c b
    · exact Eventually.of_forall fun _ _ => h
    push Not at h
    obtain ⟨r, hr, hmiss⟩ := h
    refine (eventually_lt_nhds hr).mono ?_
    rintro d hd ⟨y, hy, hyd, hyc⟩
    exact False.elim (hmiss ⟨y, hy, hyd.trans hd.le, hyc⟩)
  have pos : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, hstable⟩ := (pos.and (eventually_nhdsWithin_of_eventually_nhds stable)).exists
  refine ⟨d, hd, fun z hz hzd b hb => ?_⟩
  have hmem : u z ∈ Metric.closedBall (0 : E) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu z hz
  obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.mp (hcover hmem)
  have hdist := Metric.mem_ball.mp hzc
  obtain ⟨y, hy, hyb, hyc⟩ := hstable c hc ⟨z, hz, hzd, hdist⟩ b hb
  refine ⟨y, hy, hyb, ?_⟩
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ c).trans ((add_lt_add hyc hdist).le.trans_eq (add_halves _))

/-- Every fraction of a sufficiently small displacement is approximated
to relative accuracy η by the displacement of a group element. -/
theorem fractional {Q : MG} (π : Representation Q) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Q, ‖π.map z - 1‖ ≤ δ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ w : Q, ‖(π.map w - 1) - t • (π.map z - 1)‖ ≤ η * t * ‖π.map z - 1‖ := by
  let v (z : Q) := π.map z - 1
  let u (z : Q) := ‖v z‖⁻¹ • v z
  have hu (z : Q) (hz : 0 < ‖v z‖) : ‖u z‖ ≤ 1 := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hz).le, inv_mul_cancel₀ hz.ne']
  have hnorm (z : Q) (hz : 0 < ‖v z‖) : ‖v z‖ • u z = v z := smul_inv_smul₀ hz.ne' _
  let ε := η / 3
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨d, hd, hdir⟩ := persistent_directions u (fun z => ‖v z‖) hu hε
  refine ⟨min d ε, lt_min hd hε, ?_⟩
  intro z hz t ht
  change ‖v z‖ ≤ min d ε at hz
  change ∃ w, ‖v w - t • v z‖ ≤ η * t * ‖v z‖
  let s := t * ‖v z‖
  rcases (mul_nonneg ht.1 (norm_nonneg (v z))).eq_or_lt with hs | hs
  · refine ⟨1, ?_⟩
    have h1 : v 1 = 0 := by simp [v]
    rw [h1, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht.1, mul_assoc, ← hs, mul_zero]
  have hzpos : 0 < ‖v z‖ := hs.trans_le (mul_le_of_le_one_left (norm_nonneg _) ht.2)
  have hsε : s ≤ ε :=
    (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (le_min_iff.mp hz).2
  obtain ⟨y, hy, hyb, hyz⟩ := hdir z hzpos (le_min_iff.mp hz).1 (min s (ε * s))
    (lt_min hs (mul_pos hε hs))
  obtain ⟨hys, hyε⟩ := le_min_iff.mp hyb
  obtain ⟨k, _, hk, hrem⟩ := PowerTest.rounding hy hys
  have hstep := mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hy.le
  have hpow : ‖v (y ^ k) - ((k : ℝ) * ‖v y‖) • u y‖ ≤ (1 * s) ^ 2 := by
    rw [mul_smul, hnorm y hy, one_mul]
    exact ((linear_estimate π.map π.norm_le).2.2 y k).trans
      ((sq_le_sq₀ hstep hs.le).mpr hk)
  have he := PowerTest.vector_error hstep hk hsε (hrem.trans hyε) (hu z hzpos) hyz hpow
  refine ⟨y ^ k, ?_⟩
  change ‖v (y ^ k) - (t * ‖v z‖) • u z‖ ≤ (1 ^ 2 + 1 + 1) * ε * (t * ‖v z‖) at he
  rw [mul_smul, hnorm z hzpos] at he
  exact he.trans_eq (by unfold ε; ring)

end IU17101
