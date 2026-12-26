import Linear
import LinearEstimate
import Fractional
import Mathlib.Analysis.Convex.Combination

/-!
## Approximating small convex combinations by representation values

For a combination centered at the representation value at x, build the
approximating group element by successive left multiplications starting
at x. The change at each step approximates one weighted displacement.
The error is proportional to the weight and hence summable independently
of the size of the combination.
-/
namespace IU17101

namespace Projection

variable {Q : MG}

/-- A left multiplier giving the required fractional displacement at x. -/
theorem step (π : Representation Q) {δ D : ℝ} (hDδ : D ≤ δ)
    (hf : ∀ z : Q, ‖π.map z - 1‖ ≤ δ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ w : Q, ‖(π.map w - 1) - t • (π.map z - 1)‖ ≤ 1 / 128 * t * ‖π.map z - 1‖)
    (x z : Q) (hz : ‖π.map z - π.map x‖ ≤ D) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : Q, ‖π.map w - 1‖ ≤ 2 * t * D ∧
      ‖(π.map (w * x) - π.map x) - t • (π.map z - π.map x)‖ ≤ t * D / 128 := by
  have hzx : ‖π.map (z * x⁻¹) - 1‖ ≤ D := by
    have h := (linear_estimate π.map π.norm_le).2.1 x⁻¹ z x
    rw [mul_inv_cancel, map_one] at h
    exact h.trans_le hz
  obtain ⟨w, hw⟩ := hf _ (hzx.trans hDδ) t ht
  have htb := mul_le_mul_of_nonneg_left hzx ht.1
  have herr : ‖(π.map w - 1) - t • (π.map (z * x⁻¹) - 1)‖ ≤ t * D / 128 := by
    linarith only [hw, htb]
  refine ⟨w, ?_, ?_⟩
  · have hv := norm_sub_le_norm_sub_add_norm_sub (π.map w - 1)
      (t • (π.map (z * x⁻¹) - 1)) 0
    rw [sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.1] at hv
    linarith only [hv, herr, htb, mul_nonneg ht.1 (norm_nonneg (π.map (z * x⁻¹) - 1))]
  · have hmul : ((π.map w - 1) - t • (π.map (z * x⁻¹) - 1)) * π.map x =
        (π.map (w * x) - π.map x) - t • (π.map z - π.map x) := by
      rw [sub_mul, smul_mul_assoc, sub_mul, sub_mul, one_mul, ← map_mul, ← map_mul,
        inv_mul_cancel_right]
    rw [← hmul]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (π.norm_le x)).trans herr)

/-- Accumulate the displacements over a finite subset of the indices. -/
theorem partial_sum (π : Representation Q) {D : ℝ} (hD : 0 < D) (hsmall : D ≤ 1 / 128)
    {ι : Type} [Fintype ι] (x : Q) (t : ι → ℝ) (u : ι → π.E)
    (ht : ∀ i, 0 ≤ t i) (htsum : ∑ i, t i = 1)
    (hu : ∀ i, ‖u i‖ ≤ t i * D)
    (hstep : ∀ i, ∃ w : Q, ‖π.map w - 1‖ ≤ 2 * t i * D ∧
      ‖(π.map (w * x) - π.map x) - u i‖ ≤ t i * D / 128)
    (s : Finset ι) :
    ∃ y : Q, ‖π.map y - (π.map x + ∑ i ∈ s, u i)‖ ≤ (∑ i ∈ s, t i) * D / 32 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨w, hw, hwi⟩ := hstep i
    have hs : ‖∑ j ∈ s, u j‖ ≤ D := by
      apply (norm_sum_le _ _).trans
      apply (Finset.sum_le_sum (fun j _ => hu j)).trans
      rw [← Finset.sum_mul]
      apply mul_le_of_le_one_left hD.le
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun j _ _ => ht j)).trans_eq htsum
    let S := ∑ j ∈ s, u j
    have hfirst : ‖π.map w * (π.map y - (π.map x + S))‖ ≤ (∑ j ∈ s, t j) * D / 32 :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (π.norm_le w)).trans hy)
    have hcross : ‖(π.map w - 1) * S‖ ≤ (2 * t i * D) * (1 / 128) :=
      (norm_mul_le _ _).trans (mul_le_mul hw (hs.trans hsmall) (norm_nonneg _) (by
        have := ht i
        positivity))
    have hid : π.map (w * y) - (π.map x + (u i + S)) =
        π.map w * (π.map y - (π.map x + S)) + (π.map w - 1) * S +
          ((π.map (w * x) - π.map x) - u i) := by
      rw [map_mul, map_mul, mul_sub, mul_add, sub_mul, one_mul]
      abel
    refine ⟨w * y, ?_⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hid]
    apply (norm_add_le _ _).trans
    apply (add_le_add ((norm_add_le _ _).trans (add_le_add hfirst hcross)) hwi).trans
    linarith only [mul_nonneg (ht i) hD.le]

end Projection

/-- At a sufficiently small scale every point of the closed convex hull of the
image in a ball is within a sixteenth of its radius of an actual image point. -/
theorem projection {Q : MG} (π : Representation Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℝ, 0 < D → D ≤ δ → ∀ (x : Q) (a : π.E),
      a ∈ closure (convexHull ℝ {p : π.E | (∃ z : Q, p = π.map z) ∧ ‖p - π.map x‖ ≤ D}) →
        ∃ w : Q, ‖π.map w - a‖ < D / 16 := by
  obtain ⟨δ, hδ, hf⟩ := fractional π (1 / 128) (by norm_num)
  refine ⟨min δ (1 / 128), lt_min hδ (by norm_num), ?_⟩
  intro D hD hbound x a ha
  obtain ⟨hDδ, hsmall⟩ := le_min_iff.mp hbound
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp ha (D / 64) (by positivity)
  obtain ⟨ι, hι, t, p, ht, htsum, hp, hcomb⟩ := mem_convexHull_iff_exists_fintype.mp hb
  let u (i : ι) := t i • (p i - π.map x)
  have hu (i : ι) : ‖u i‖ ≤ t i * D := by
    unfold u
    rw [norm_smul, Real.norm_of_nonneg (ht i)]
    exact mul_le_mul_of_nonneg_left (hp i).2 (ht i)
  have hstep (i : ι) : ∃ w : Q, ‖π.map w - 1‖ ≤ 2 * t i * D ∧
      ‖(π.map (w * x) - π.map x) - u i‖ ≤ t i * D / 128 := by
    have hti : t i ≤ 1 :=
      (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)).trans_eq htsum
    obtain ⟨⟨z, hz⟩, hi⟩ := hp i
    unfold u
    rw [hz] at hi ⊢
    exact Projection.step π hDδ hf x z hi (t i) ⟨ht i, hti⟩
  obtain ⟨w, hw⟩ := Projection.partial_sum π hD hsmall x t u ht htsum hu hstep Finset.univ
  have hsum : π.map x + (∑ i, u i) = b := by
    simp only [u, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, htsum, one_smul, hcomb]
    abel
  rw [hsum, htsum, one_mul] at hw
  rw [dist_comm, dist_eq_norm] at hab
  refine ⟨w, lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ b _) ?_⟩
  linarith only [hw, hab, hD]

end IU17101
