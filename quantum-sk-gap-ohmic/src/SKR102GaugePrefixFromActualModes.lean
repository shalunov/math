module

public import SKR102GaugeExactFinitePrefixBound

@[expose] public section


noncomputable section
open Micro Matrix
open scoped InnerProductSpace
namespace SK.PhysicalRenewal.Mehl

variable {I E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def r102_prefixModeMap {k : ℕ} (S : Submodule ℝ E)
    (f : Module.Basis (Cube k) ℝ S) (e : Cube k→ℝ) : S→ₗ[ℝ] S :=
  f.constr ℝ (fun i=>e i • f i)

private theorem r102_prefixModeMap_at {k : ℕ} {S : Submodule ℝ E}
    (f : Module.Basis (Cube k) ℝ S) (e : Cube k→ℝ) (i : Cube k) :
    r102_prefixModeMap S f e (f i)=e i • f i := by
  unfold r102_prefixModeMap
  exact f.constr_basis ℝ _ i

private theorem r102_prefixModeMap_agrees {k : ℕ} {S : Submodule ℝ E}
    (f : Module.Basis (Cube k) ℝ S) (e : Cube k→ℝ) (A : S→ₗ[ℝ] E)
    (h : ∀ i,A (f i)=e i • (f i:E)) (z : S) :
    (r102_prefixModeMap S f e z:E)=A z := by
  have hEq : S.subtype.comp (r102_prefixModeMap S f e)=A := by
    apply f.ext
    intro i
    rw [LinearMap.comp_apply,r102_prefixModeMap_at,h]
    rfl
  exact congrArg (fun f : S→ₗ[ℝ] E=>f z) hEq

/-- Construct, rather than assume, the finite restrictions and their
Hermitian part, from the exact genuine eigenspace equations and the
original full-domain quadratic form. This is the local dynamical
inequality for one invariant prefix. -/
theorem r102_finite_prefix_bound_from_actual_modes
    {k : ℕ} {β t : ℝ} (hb : 0<β) (ht : t∈Set.Icc 0 β)
    (b : HilbertBasis I ℝ E) (d : I→ℝ)
    (hS : Summable (fun i=>Real.exp (-β*d i))) (S : Submodule ℝ E)
    [FiniteDimensional ℝ S] (hDom : S≤(r102SpectralNumber b d).domain)
    (c : OrthonormalBasis (Cube k) ℝ S) (f : Module.Basis (Cube k) ℝ S)
    (J : S→ₗ[ℝ] E) (U₀ V₀ : E→L[ℝ] E) (e : Cube k→ℝ)
    (hJ : ∀ i,J (f i)=e i • (f i:E))
    (hU : ∀ i,U₀ (f i:E)=Real.exp (t*e i) • (f i:E))
    (hV : ∀ i,V₀ (f i:E)=Real.exp ((β-t)*e i) • (f i:E))
    (hF : ∀ z : S, ⟪(z:E),J z⟫_ℝ =
      -⟪(z:E),r102SpectralNumber b d ⟨(z:E),hDom z.property⟩⟫_ℝ) :
    (∑ i : Cube k,⟪U₀ (c i:E),V₀ (c i:E)⟫_ℝ)≤∑' j,Real.exp (-β*d j) := by
  let L := r102_prefixModeMap S f e
  let U := r102_prefixModeMap S f (fun i=>Real.exp (t*e i))
  let V := r102_prefixModeMap S f (fun i=>Real.exp ((β-t)*e i))
  let H : S→ₗ[ℝ] S := (1/2:ℝ) • (L.adjoint+L)
  have hL i : L (f i)=e i • f i := r102_prefixModeMap_at f e i
  have u i : U (f i)=Real.exp (t*e i) • f i := r102_prefixModeMap_at f _ i
  have v i : V (f i)=Real.exp ((β-t)*e i) • f i := r102_prefixModeMap_at f _ i
  have hRow : r102RealOrthogonalRows c H =
      (1/2:ℝ) • (star (r102RealOrthogonalRows c L)+r102RealOrthogonalRows c L) := by
    ext i j
    simp only [r102RealOrthogonalRows,Matrix.smul_apply,Matrix.add_apply,Matrix.star_apply,c.repr_apply_apply]
    rw [show H (c j)=(1/2:ℝ) • (L.adjoint (c j)+L (c j)) by rfl,
      inner_smul_right,inner_add_right,LinearMap.adjoint_inner_right,
      Complex.star_def,Complex.conj_ofReal,Algebra.smul_def,real_inner_comm (L (c i)) (c j)]
    let x := ⟪L (c i),c j⟫_ℝ
    let y := ⟪c i,L (c j)⟫_ℝ
    change (algebraMap ℝ ℂ) ((1/2)*(x+y)) =
      (algebraMap ℝ ℂ) (1/2)*((algebraMap ℝ ℂ) x+(algebraMap ℝ ℂ) y)
    rw [map_mul,map_add]
  have hH : H.IsSymmetric := by
    intro x y
    simp only [H,LinearMap.smul_apply,LinearMap.add_apply,inner_smul_left,inner_smul_right,
      inner_add_left,inner_add_right,RCLike.conj_to_real,LinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_right,add_comm]
  have hForm (z : S) : ⟪z,H z⟫_ℝ =
      -⟪(z:E),r102SpectralNumber b d ⟨(z:E),hDom z.property⟩⟫_ℝ := by
    have hz : ⟪z,H z⟫_ℝ=⟪z,L z⟫_ℝ := by
      change ⟪z,(1/2:ℝ) • (L.adjoint z+L z)⟫_ℝ=_
      rw [inner_smul_right,inner_add_right,LinearMap.adjoint_inner_right,real_inner_comm (L z) z]
      ring
    rw [hz]
    change ⟪(z:E),(L z:E)⟫_ℝ=_
    rw [r102_prefixModeMap_agrees f e J hJ z]
    exact hF z
  have Hbound := r102_exact_finite_prefix_pair_le_true_heat hb ht b d hS S hDom c f L U V H e hL u v hRow hH hForm
  refine (le_of_eq ?_).trans Hbound
  apply Finset.sum_congr rfl
  intro i _
  change ⟪U₀ (c i:E),V₀ (c i:E)⟫_ℝ = ⟪(U (c i):E),(V (c i):E)⟫_ℝ
  have HU := r102_prefixModeMap_agrees f (fun i=>Real.exp (t*e i)) (U₀.toLinearMap.comp S.subtype) hU (c i)
  have HV := r102_prefixModeMap_agrees f (fun i=>Real.exp ((β-t)*e i)) (V₀.toLinearMap.comp S.subtype) hV (c i)
  exact congrArg₂ (inner ℝ) HU.symm HV.symm

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_finite_prefix_bound_from_actual_modes
