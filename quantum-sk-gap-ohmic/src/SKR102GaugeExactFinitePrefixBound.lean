module

public import SKR102GaugeFiniteTraceRows
public import SKR102GaugeHermitianEigenCompression

@[expose] public section


noncomputable section
open NormedSpace Matrix Micro
open scoped InnerProductSpace Matrix.Norms.Operator
namespace SK.PhysicalRenewal.Mehl

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual finite physical prefix estimate, with the exact eigenrows
of its two adjacent heat operators and the exact Hermitian compression
form explicitly supplied. No estimate for the finite prefix is assumed.
The comparison on the right lives on the untruncated physical domain. -/
theorem r102_exact_finite_prefix_pair_le_true_heat
    {k : ℕ} {β t : ℝ} (hb : 0<β) (ht : t∈Set.Icc 0 β)
    (b : HilbertBasis I ℝ E) (d : I→ℝ)
    (hS : Summable (fun i=>Real.exp (-β*d i))) (S : Submodule ℝ E)
    [FiniteDimensional ℝ S] (hDom : S≤(r102SpectralNumber b d).domain)
    (c : OrthonormalBasis (Cube k) ℝ S) (f : Module.Basis (Cube k) ℝ S)
    (L U V H : S→ₗ[ℝ] S) (e : Cube k→ℝ)
    (hL : ∀ i,L (f i)=e i • f i)
    (hU : ∀ i,U (f i)=Real.exp (t*e i) • f i)
    (hV : ∀ i,V (f i)=Real.exp ((β-t)*e i) • f i)
    (hRow : r102RealOrthogonalRows c H =
      (1/2:ℝ) • (star (r102RealOrthogonalRows c L)+r102RealOrthogonalRows c L))
    (hH : H.IsSymmetric)
    (hForm : ∀ z : S, ⟪z,H z⟫_ℝ =
      -⟪(z:E),r102SpectralNumber b d ⟨(z:E),hDom z.property⟩⟫_ℝ) :
    (∑ i : Cube k,⟪U (c i),V (c i)⟫_ℝ)≤∑' j,Real.exp (-β*d j) := by
  classical
  obtain ⟨C,h⟩ := r102_gauge_finite_shared_diagonalization c f
  let A := r102RealOrthogonalRows c L
  have u : exp (t • A) = r102RealOrthogonalRows c U := by
    have z : A=(C:SK.SpinMat k)*diagonal (fun i=>(e i:ℂ))*(↑C⁻¹:SK.SpinMat k) := h L e hL
    rw [z,r102_gauge_finite_exp,h U _ hU]
  have v : exp ((β-t) • A) = r102RealOrthogonalRows c V := by
    have z : A=(C:SK.SpinMat k)*diagonal (fun i=>(e i:ℂ))*(↑C⁻¹:SK.SpinMat k) := h L e hL
    rw [z,r102_gauge_finite_exp,h V _ hV]
  have hRow' : (β/2) • (star A+A)=β • r102RealOrthogonalRows c H := by
    rw [hRow,smul_smul]
    congr 1
    ring
  let dS := Module.finrank ℝ S
  have hN : Fintype.card (Cube k)=Fintype.card (Fin dS) := by
    rw [Fintype.card_fin]
    exact (Module.finrank_eq_card_basis c.toBasis).symm
  let Eidx : Cube k ≃ Fin dS := Fintype.equivOfCardEq hN
  let bc := (hH.eigenvectorBasis (rfl : Module.finrank ℝ S=dS)).toBasis.reindex Eidx.symm
  let en (i : Cube k) := hH.eigenvalues (rfl : Module.finrank ℝ S=dS) (Eidx i)
  have be (i : Cube k) : H (bc i)=en i • bc i := by
    simp [bc,en]
  obtain ⟨C',hh⟩ := r102_gauge_finite_shared_diagonalization c bc
  have zH := hh H en be
  have hc : SK.realTr (exp (β • r102RealOrthogonalRows c H)) = ∑ i : Cube k,Real.exp (β*en i) := by
    rw [zH,r102_gauge_finite_exp_trace]
  have hc' : (∑ i : Cube k,Real.exp (β*en i)) = ∑ i : Fin dS,Real.exp (β*hH.eigenvalues rfl i) :=
    Fintype.sum_equiv Eidx _ _ (fun _=>rfl)
  calc
    _ = SK.realTr (exp (t • A) * exp ((β-t) • star A)) := by
      have v' : exp ((β-t) • star A)=star (r102RealOrthogonalRows c V) := by
        rw [←v,NormedSpace.star_exp,star_smul,star_trivial (β-t : ℝ)]
      rw [u,v',r102_gauge_finite_trace_rows]
    _ ≤ SK.realTr (exp ((β/2) • (star A+A))) :=
      r102_gauge_dyadic_two_pin_compression A hb ht
    _ = (∑ i : Fin dS,Real.exp (β*hH.eigenvalues rfl i)) := by rw [hRow',hc,hc']
    _ ≤ _ := r102_gauge_hermitian_eigen_compression_le_full b d β hS S hDom H hH hForm

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_exact_finite_prefix_pair_le_true_heat
