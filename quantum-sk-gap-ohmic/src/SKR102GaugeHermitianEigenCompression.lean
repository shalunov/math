module

public import SKR102PhysicalGaugeCompressionJensen
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section


noncomputable section
open scoped InnerProductSpace
namespace SK.PhysicalRenewal.Mehl

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Apply the same physical spectral Jensen bound to the actual
finite Hermitian compression. Its eigenvectors live in the common
full energy domain via the isometric physical prefix inclusion. -/
theorem r102_gauge_hermitian_eigen_compression_le_full
    (b : HilbertBasis I ℝ E) (e : I→ℝ) (t : ℝ)
    (hS : Summable (fun i=>Real.exp (-t*e i))) (S : Submodule ℝ E)
    [FiniteDimensional ℝ S] (D : S≤(r102SpectralNumber b e).domain)
    (L : S→ₗ[ℝ] S) (hL : L.IsSymmetric)
    (hForm : ∀ z : S, ⟪z,L z⟫_ℝ =
      -⟪(z:E),r102SpectralNumber b e ⟨(z:E),D z.property⟩⟫_ℝ) :
    (∑ i : Fin (Module.finrank ℝ S),Real.exp (t*hL.eigenvalues rfl i))≤
      ∑' j,Real.exp (-t*e j) := by
  let v := hL.eigenvectorBasis (rfl : Module.finrank ℝ S=Module.finrank ℝ S)
  let u (i : Fin (Module.finrank ℝ S)) : (r102SpectralNumber b e).domain :=
    ⟨(v i:E),D (v i).property⟩
  have ho : Orthonormal ℝ (fun i=>(u i:E)) :=
    v.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  have he (i : Fin (Module.finrank ℝ S)) :
      hL.eigenvalues rfl i = -⟪(u i:E),r102SpectralNumber b e (u i)⟫_ℝ := by
    have H := hForm (v i)
    have ein : L (v i) = hL.eigenvalues rfl i • v i := hL.apply_eigenvectorBasis rfl i
    rw [ein,inner_smul_right,real_inner_self_eq_norm_sq,v.orthonormal.norm_eq_one,one_pow,mul_one] at H
    exact H
  calc
    _ = ∑ i : Fin (Module.finrank ℝ S),Real.exp (-t*⟪(u i:E),r102SpectralNumber b e (u i)⟫_ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [he]
      congr 1
      ring
    _ ≤ _ := r102_gauge_compression_trace_le_full b e t hS u ho

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_hermitian_eigen_compression_le_full
