module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

namespace SKFock

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a densely defined symmetric operator, a single onto real shift suffices for
self-adjointness. The adjoint and domains here are genuine Mathlib partial linear maps. -/
theorem selfAdjoint_of_surjective_real_shift (A : E →ₗ.[ℝ] E)
    (hD : Dense (A.domain : Set E)) (hA : A.IsFormalAdjoint A) (R : ℝ)
    (hR : Function.Surjective (fun u : A.domain => A u + R • (u : E))) :
    IsSelfAdjoint A := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm _ (hA.le_adjoint hD)
  have hmem (v : A.adjoint.domain) : (v : E) ∈ A.domain := by
    obtain ⟨u, hu⟩ := hR (A.adjoint v + R • (v : E))
    have huv : (u : E) = (v : E) := by
      apply (dense_univ : Dense (Set.univ : Set E)).eq_of_inner_left ℝ
      intro w _
      obtain ⟨z, rfl⟩ := hR w
      have hh := congrArg (fun t : E => inner ℝ t (z : E)) hu
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hh
      rw [hA u z, LinearPMap.adjoint_isFormalAdjoint hD v z] at hh
      simpa only [inner_add_right, inner_smul_right] using hh
    rw [← huv]
    exact u.property
  refine ⟨fun v hv => hmem ⟨v, hv⟩, ?_⟩
  intro v v' hv
  apply hD.eq_of_inner_left ℝ
  intro w hw
  have ha := LinearPMap.adjoint_isFormalAdjoint hD v ⟨w, hw⟩
  rw [hv] at ha
  exact ha.trans (hA v' ⟨w, hw⟩).symm

omit [CompleteSpace E] in
/-- Exact symmetric inverse of an onto real shift from the original domain. -/
theorem inverse_real_shift_symmetric (A : E →ₗ.[ℝ] E)
    (hA : A.IsFormalAdjoint A) (R : ℝ) (T : E →L[ℝ] E)
    (lift : E → A.domain) (hlift : ∀ u, (lift u : E) = T u)
    (hsolve : ∀ u, A (lift u) + R • (lift u : E) = u) :
    T.toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (T u) v = inner ℝ u (T v)
  have e := hA (lift u) (lift v)
  rw [← hlift u, ← hlift v]
  calc
    _ = inner ℝ (lift u : E) (A (lift v) + R • (lift v : E)) :=
      congrArg (inner ℝ (lift u : E)) (hsolve v).symm
    _ = inner ℝ (A (lift u) + R • (lift u : E)) (lift v : E) := by
      simp only [inner_add_right, inner_add_left, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, e]
    _ = _ := congrArg (fun t : E => inner ℝ t (lift v : E)) (hsolve u)

omit [CompleteSpace E] in
/-- Every nonzero resolvent mode is an actual mode of the unbounded operator, not a
finite-dimensional truncation mode. -/
theorem inverse_mode_is_original_mode (A : E →ₗ.[ℝ] E) (R : ℝ) (T : E →L[ℝ] E)
    (lift : E → A.domain) (hlift : ∀ u, (lift u : E) = T u)
    (hsolve : ∀ u, A (lift u) + R • (lift u : E) = u)
    (μ : ℝ) (hμ : μ ≠ 0) (u : E) (hu : T u = μ • u) :
    ∃ v : A.domain, (v : E) = u ∧ A v = (μ⁻¹ - R) • u := by
  let v : A.domain := μ⁻¹ • lift u
  have hv : (v : E) = u := by
    change μ⁻¹ • (lift u : E) = u
    rw [hlift, hu, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hA : A v = μ⁻¹ • A (lift u) := by
    change A.toFun (μ⁻¹ • lift u) = _
    exact map_smul A.toFun _ _
  refine ⟨v, hv, ?_⟩
  have hs := congrArg (fun w : E => μ⁻¹ • w) (hsolve u)
  change μ⁻¹ • (A (lift u) + R • (lift u : E)) = μ⁻¹ • u at hs
  rw [smul_add, ← hA, smul_comm _ R, show μ⁻¹ • (lift u : E) = (v : E) from rfl, hv] at hs
  rw [sub_smul]
  exact eq_sub_of_add_eq hs

end SKFock

#print axioms SKFock.selfAdjoint_of_surjective_real_shift
#print axioms SKFock.inverse_real_shift_symmetric
#print axioms SKFock.inverse_mode_is_original_mode
