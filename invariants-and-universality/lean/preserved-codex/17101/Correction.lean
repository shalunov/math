import Linear
import LinearEstimate
import PowerBound
import PowerTest
import Regularize

/-!
## Removing the additive error from a homomorphism into a compact matrix group

Regularize against the operator distance. A finite net of normalized small
displacements and a quadratic power estimate replace the tangent-space limit.
The target and its rescaling are fixed before the source group is chosen.
-/
namespace IU17101

open InvariantsUniversality.LCLower

@[instance_reducible] private noncomputable def scaledMetric (K : MG) (c : ℝ) (hc : 0 < c) : MetricSpace K where
  dist x y := c * dist x y
  dist_self x := by rw [dist_self, mul_zero]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle x y z) hc.le
  eq_of_dist_eq_zero h := dist_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc.ne')

@[instance_reducible] private noncomputable def scaled (K : MG) [hK : CompactSpace K]
    (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) : MetricSpace K :=
  @MetricSpace.replaceTopology K K.met.toUniformSpace.toTopologicalSpace (scaledMetric K c hc)
    (@topology_of_weaker K K.met hK (scaledMetric K c hc)
      (fun x y => mul_le_of_le_one_left (dist_nonneg (x := x) (y := y)) hc'))

theorem rescale (K : MG) [hK : CompactSpace K] (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ (R : MG) (_ : CompactSpace R) (e : K ≃* R),
      ∀ x y, dist (e x) (e y) = c * dist x y := by
  have hle (x y : K) : c * dist x y ≤ dist x y := mul_le_of_le_one_left dist_nonneg hc'
  obtain ⟨htg, hsep, hcl, hbound, hleft, hright⟩ := K.eligible
  have hR : @Eligible K K.grp (scaled K c hc hc') :=
    @Eligible.mk K K.grp (scaled K c hc hc') htg hsep hcl
      (fun x y => (hle x y).trans (hbound x y))
      (fun a x y => congrArg (c * ·) (hleft a x y))
      (fun a x y => congrArg (c * ·) (hright a x y))
  exact ⟨⟨K, K.grp, scaled K c hc hc', hR⟩, hK, MulEquiv.refl K, fun _ _ => rfl⟩

theorem power_margin (Q : MG) [CompactSpace Q] (hp : Linear Q)
    (γ : ℝ) (hg : 0 < γ) (η : ℝ) (hη : 0 < η) :
    ∃ (K : MG) (_ : CompactSpace K) (e : Q ≃* K) (a : ℝ), 0 < a ∧
      (∀ x y, dist (e x) (e y) ≤ dist x y ∧ dist x y ≤ dist (e x) (e y) + γ) ∧
      ∀ z : K, z ≠ 1 → ∃ k : ℕ, 0 < k ∧
        (1 - η) * k * dist z 1 + a ≤ dist (z ^ k) 1 := by
  obtain ⟨π, hi⟩ := hp
  obtain ⟨hl, hr, hpow⟩ := linear_estimate (Q := Q) π.map π.norm_le
  let r (x y : Q) := ‖π.map x - π.map y‖
  have hc : Continuous (Function.uncurry r) :=
    ((π.cont.comp continuous_fst).sub (π.cont.comp continuous_snd)).norm
  obtain ⟨K, hK, e, A, hA, h⟩ := regularize Q r hc
    (fun _ _ hxy => norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne hxy)))
    (fun x => by simp [r]) (fun x y => norm_sub_rev _ _)
    (fun x y z => norm_sub_le_norm_sub_add_norm_sub _ _ _) hl hr γ hg
  let v (x : K) := π.map (e.symm x) - 1
  have he : Continuous e := Metric.continuous_iff.mpr fun y ε hε =>
    ⟨ε, hε, fun x hx => ((h x y).1).trans_lt hx⟩
  have hi' : Continuous e.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) he).symm.continuous
  have hv : Continuous v := (π.cont.comp hi').sub continuous_const
  have hvpow (z : K) (k : ℕ) :
      ‖v (z ^ k) - (k : ℝ) • v z‖ ≤ ((k : ℝ) * ‖v z‖)^2 := by
    simpa only [v, map_pow e.symm] using hpow (e.symm z) k
  obtain ⟨B, hB, hvB⟩ := power_bound K v hv (by simp [v]) hvpow
  have hL (z w : K) : dist w 1 ≤ dist z 1 + A * ‖v z - v w‖ := by
    apply (dist_triangle_left w 1 z).trans
    rw [add_comm (dist z w)]
    apply add_le_add le_rfl
    simpa only [r, v, sub_sub_sub_cancel_right, e.apply_symm_apply] using
      (h (e.symm z) (e.symm w)).2.2
  obtain ⟨a, ha, htest⟩ := power_test v (fun z => dist z 1)
    (fun _ hz => dist_pos.mpr hz) A B hA hB hvB hL hvpow η hη
  exact ⟨K, hK, e, a, ha, fun x y => ⟨(h x y).1, (h x y).2.1⟩, htest⟩

private theorem len_pair (G : MG) (x y : G) : dist (x⁻¹ * y) 1 = dist x y := by
  rw [← G.eligible.left x (x⁻¹ * y) 1, mul_inv_cancel_left, mul_one, dist_comm]

/-- A single corrected metric removes sufficiently small additive expansion
for every homomorphism from a guest, without any loss depending on the guest. -/
theorem correct (Q : MG) [CompactSpace Q] (hp : Linear Q) (ε : ℝ) (he : 0 < ε) :
    ∃ (R : MG) (_ : CompactSpace R) (j : Q ≃* R) (a : ℝ), 0 < a ∧
      (∀ x y, dist x y ≤ dist (j x) (j y) + ε) ∧
      ∀ (G : MG) (f : G →* Q), (∀ x y, dist (f x) (f y) ≤ dist x y + a) →
        ∀ x y, dist (j (f x)) (j (f y)) ≤ dist x y := by
  let η := min (ε / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos he) (by norm_num)
  have hη₁ : η ≤ ε / 2 := min_le_left _ _
  have hη₂ : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨K, hK, e, a, ha, hd, ht⟩ := power_margin Q hp (ε / 2) (half_pos he) η hη
  obtain ⟨R, hR, u, hu⟩ := rescale K (1 - η) (by linarith) (by linarith)
  refine ⟨R, hR, e.trans u, a, ha, ?_, ?_⟩
  · intro x y
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, hu]
    linarith only [(hd x y).2, hη₁,
      mul_le_mul_of_nonneg_left (K.eligible.bounded (e x) (e y)) hη.le]
  intro G f hf
  let h := e.toMonoidHom.comp f
  have hh (z : G) : dist (h z) 1 ≤ dist z 1 + a := by
    have h1 := (hd (f z) (f 1)).1.trans (hf z 1)
    rwa [map_one, map_one] at h1
  have hlen (z : G) : (1 - η) * dist (h z) 1 ≤ dist z 1 := by
    by_cases hz : h z = 1
    · rw [hz, dist_self, mul_zero]
      exact dist_nonneg
    obtain ⟨k, hk, hpow⟩ := ht (h z) hz
    have hm := hh (z ^ k)
    rw [map_pow] at hm
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    apply (mul_le_mul_iff_right₀ hk').mp
    linarith only [hpow, hm, dist_pow_one_le G z k]
  intro x y
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, hu]
  have hxy := hlen (x⁻¹ * y)
  rwa [map_mul, map_inv, len_pair, len_pair] at hxy

end IU17101
