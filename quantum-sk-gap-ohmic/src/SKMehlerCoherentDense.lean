module

public import SKMehlerCoherentTotal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace SK.PhysicalRenewal.Mehl

abbrev PhysicalL2 := Lp ℝ 2 (volume : Measure ℝ)

def coherentLp (Ω : ℝ) (hΩ : 0 < Ω) (z : ℝ) : PhysicalL2 :=
  (coherent_memLp hΩ z).toLp (coherentTest Ω z)

theorem coherentLp_ae (Ω : ℝ) (hΩ : 0 < Ω) (z : ℝ) :
    coherentLp Ω hΩ z =ᵐ[volume] coherentTest Ω z :=
  (coherent_memLp hΩ z).coeFn_toLp

theorem coherentLp_inner (Ω : ℝ) (hΩ : 0 < Ω) (z w : ℝ) :
    ⟪coherentLp Ω hΩ z, coherentLp Ω hΩ w⟫_ℝ =
      Real.exp (Ω*z*w/2) * Real.sqrt (Real.pi/Ω) := by
  rw [L2.inner_def, ←coherent_gram Ω z w]
  apply integral_congr_ae
  filter_upwards [coherentLp_ae Ω hΩ z,coherentLp_ae Ω hΩ w] with x hz hw
  simp only [hz,hw,Real.inner_apply]

/-- The actual coherent probes span a dense subspace of physical Lebesgue L².
This is a topology statement about the true Hilbert space, not a formal moment
identity or a finite energy cutoff. -/
theorem coherentLp_dense (Ω : ℝ) (hΩ : 0 < Ω) :
    Dense ((Submodule.span ℝ (range (coherentLp Ω hΩ))) : Set PhysicalL2) := by
  let K : Submodule ℝ PhysicalL2 := Submodule.span ℝ (range (coherentLp Ω hΩ))
  have hK : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    have hOrth (z : ℝ) : (∫ x, u x * coherentTest Ω z x) = 0 := by
      have hZ : coherentLp Ω hΩ z ∈ K := Submodule.subset_span ⟨z,rfl⟩
      have hZ' := (K.mem_orthogonal u).mp hu (coherentLp Ω hΩ z) hZ
      calc
        _ = ⟪coherentLp Ω hΩ z, u⟫_ℝ := by
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [coherentLp_ae Ω hΩ z] with x hz
          rw [Real.inner_apply,hz,mul_comm]
        _ = 0 := hZ'
    have hzero := coherent_total hΩ (Lp.memLp u) hOrth
    rw [Submodule.mem_bot]
    apply Lp.ext
    exact hzero.trans (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)).symm
  rw [dense_iff_closure_eq]
  change (K.topologicalClosure : Set PhysicalL2) = univ
  rw [←K.orthogonal_orthogonal_eq_closure,hK,Submodule.bot_orthogonal_eq_top,Submodule.top_coe]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every bounded operator between the declared actual Hilbert spaces is
determined by its physical coherent probes. -/
theorem coherentLp_ext (Ω : ℝ) (hΩ : 0 < Ω) {A B : PhysicalL2 →L[ℝ] E}
    (h : ∀ z, A (coherentLp Ω hΩ z) = B (coherentLp Ω hΩ z)) :
    A = B := by
  let K : Submodule ℝ PhysicalL2 := Submodule.span ℝ (range (coherentLp Ω hΩ))
  have hK : K ≤ LinearMap.ker (A-B).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    change (A - B) (coherentLp Ω hΩ z) = 0
    rw [sub_apply,sub_eq_zero]
    exact h z
  have hd := (coherentLp_dense Ω hΩ).closure_eq
  have hcl := closure_minimal
    (show (K : Set PhysicalL2) ⊆ {u | A u = B u} from fun u hu => by
      have hh := hK hu
      change (A-B) u = 0 at hh
      change A u = B u
      rwa [sub_apply,sub_eq_zero] at hh)
    (isClosed_eq A.continuous B.continuous)
  change closure (K : Set PhysicalL2) = univ at hd
  rw [hd] at hcl
  exact ContinuousLinearMap.ext fun u => hcl (mem_univ u)

#print axioms coherentLp_inner
#print axioms coherentLp_dense
#print axioms coherentLp_ext

end SK.PhysicalRenewal.Mehl
