module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

namespace SKFock

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bounded vacuum resolvent shorted by constraint vectors.  No matrix inverse
and no analytic representation theorem is used in this construction. -/
noncomputable def shorted (A : E →L[ℝ] E) (P : Submodule ℝ E) [P.HasOrthogonalProjection] :
    E →L[ℝ] E :=
  A.comp (Pᗮ.starProjection.comp A)

theorem shorted_symmetric (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] :
    (shorted A P).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (A (Pᗮ.starProjection (A u))) v =
    inner ℝ u (A (Pᗮ.starProjection (A v)))
  exact (hA _ _).trans ((Pᗮ.inner_starProjection_left_eq_right _ _).trans (hA _ _))

theorem shorted_quadratic (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] (u : E) :
    inner ℝ (shorted A P u) u = ‖Pᗮ.orthogonalProjectionOnto (A u)‖^2 := by
  change inner ℝ (A (Pᗮ.starProjection (A u))) u = _
  calc
    _ = inner ℝ (Pᗮ.starProjection (A u)) (A u) := hA (Pᗮ.starProjection (A u)) u
    _ = _ := by simpa only [RCLike.re_to_real] using Pᗮ.re_inner_starProjection_eq_normSq (A u)

theorem shorted_norm_le_one (A : E →L[ℝ] E) (hA : ‖A‖ ≤ 1)
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] : ‖shorted A P‖ ≤ 1 := by
  calc
    _ ≤ ‖A‖ * (‖Pᗮ.starProjection‖ * ‖A‖) := by
      unfold shorted
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * 1) := mul_le_mul hA
      (mul_le_mul Pᗮ.starProjection_norm_le hA (norm_nonneg _) zero_le_one)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = _ := by ring

theorem shorted_compact (A : E →L[ℝ] E) (hA : IsCompactOperator A)
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] : IsCompactOperator (shorted A P) :=
  hA.comp_clm (Pᗮ.starProjection.comp A)

/-- If A²(s+t) satisfies the physical constraint and A t lies in the squeezed
bath span P, the constrained output is exactly the bounded shorted operator. -/
theorem shorted_eq_of_constraints (A : E →L[ℝ] E) (P : Submodule ℝ E)
    [P.HasOrthogonalProjection] (s t : E) (ht : A t ∈ P) (h : A (s+t) ∈ Pᗮ) :
    shorted A P s = A (A (s+t)) := by
  have hz : Pᗮ.starProjection (A t) = 0 := P.starProjection_orthogonal_apply_eq_zero ht
  have hfix : Pᗮ.starProjection (A (s+t)) = A (s+t) := starProjection_eq_self_iff.mpr h
  have hp : Pᗮ.starProjection (A s) = A (s+t) := by
    simpa only [map_add, hz, add_zero] using hfix
  change A (Pᗮ.starProjection (A s)) = _
  rw [hp]

/-- Concrete finite generator test of the constraint through A using symmetry. -/
theorem span_constraint {J : Type*} (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (B : J → E) (s : E) (h : ∀ j, inner ℝ (B j) (A (A s)) = 0) :
    A s ∈ (span ℝ (Set.range fun j => A (B j)))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  rw [real_inner_comm]
  refine span_induction (p := fun v _ => inner ℝ v (A s) = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    exact (hA _ _).trans (h j)
  · exact inner_zero_left _
  · intro x y _ _ hx hy
    rw [inner_add_left, hx, hy, add_zero]
  · intro r v _ hv
    rw [inner_smul_left, hv, mul_zero]

/-- All positive-axis constrained outputs are resolvents of the same bounded
shorted operator; x=1 is the fixed reference, not an approximation. -/
theorem shorted_shift_identity (A : E →L[ℝ] E) (P : Submodule ℝ E)
    [P.HasOrthogonalProjection] (s t y : E) (x : ℝ) (ht : A t ∈ P)
    (hy : A (A (s + t + (1-x) • y)) = y) (hp : A (s + t + (1-x) • y) ∈ Pᗮ) :
    y + (x-1) • shorted A P y = shorted A P s := by
  have he : s + (1-x) • y + t = s + t + (1-x) • y := by abel
  have h := shorted_eq_of_constraints A P (s+(1-x) • y) t ht (by rwa [he])
  rw [he, hy, map_add, map_smul] at h
  have hh : (x-1) • shorted A P y = -((1-x) • shorted A P y) := by
    rw [show x - 1 = -(1-x) by ring, neg_smul]
  rw [hh]
  calc
    _ = (shorted A P s + (1-x) • shorted A P y) + -((1-x) • shorted A P y) :=
      congrArg (fun z => z + -((1-x) • shorted A P y)) h.symm
    _ = _ := by abel

end SKFock

#print axioms SKFock.shorted_symmetric
#print axioms SKFock.shorted_quadratic
#print axioms SKFock.shorted_compact
#print axioms SKFock.shorted_shift_identity
