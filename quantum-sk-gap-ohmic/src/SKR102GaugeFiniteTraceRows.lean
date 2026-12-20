module

public import SKR102GaugeFiniteMatrixExponent

@[expose] public section


noncomputable section
open Matrix Micro
open scoped InnerProductSpace BigOperators
namespace SK.PhysicalRenewal.Mehl

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Matrix rows of the restricted actual heat in a finite orthonormal
physical prefix, complexified only for the inherited dyadic trace lemma. -/
def r102RealOrthogonalRows {k : ℕ} (c : OrthonormalBasis (Cube k) ℝ W)
    (A : W→ₗ[ℝ] W) : SK.SpinMat k :=
  fun i j=>((c.repr (A (c j)) i:ℝ):ℂ)

/-- The finite complex-matrix operation is exactly the original REAL
inner-product pairing of the genuine two heat restrictions. -/
theorem r102_gauge_finite_trace_rows {k : ℕ} (c : OrthonormalBasis (Cube k) ℝ W)
    (A B : W→ₗ[ℝ] W) :
    SK.realTr (r102RealOrthogonalRows c A * star (r102RealOrthogonalRows c B)) =
      ∑ i : Cube k,⟪A (c i),B (c i)⟫_ℝ := by
  classical
  unfold SK.realTr
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.star_apply,
    r102RealOrthogonalRows,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←c.repr.inner_map_map,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  simp only [Pi.star_apply,star_trivial]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_re]

/-- One and the same basis-change unit simultaneously diagonalizes
the finite conjugate generator and both finite heat restrictions when
their eigenrows use the true gauged energy modes. -/
theorem r102_gauge_finite_shared_diagonalization {k : ℕ}
    (c : OrthonormalBasis (Cube k) ℝ W) (f : Module.Basis (Cube k) ℝ W) :
    ∃ C : (SK.SpinMat k)ˣ, ∀ (L : W→ₗ[ℝ] W) (e : Cube k→ℝ),
      (∀ i,L (f i)=e i • f i) →
      r102RealOrthogonalRows c L = (C:SK.SpinMat k)*
        diagonal (fun i=>(e i:ℂ))*(↑C⁻¹:SK.SpinMat k) := by
  classical
  let φ : Matrix (Cube k) (Cube k) ℝ →+* SK.SpinMat k :=
    Complex.ofRealHom.mapMatrix
  let P := c.toBasis.toMatrix f
  let Q := f.toMatrix c.toBasis
  have hpq : φ P*φ Q=1 := by
    rw [←map_mul,Module.Basis.toMatrix_mul_toMatrix_flip,map_one]
  have hqp : φ Q*φ P=1 := by
    rw [←map_mul,Module.Basis.toMatrix_mul_toMatrix_flip,map_one]
  let C : (SK.SpinMat k)ˣ := ⟨φ P,φ Q,hpq,hqp⟩
  refine ⟨C,?_⟩
  intro L e h
  have d : LinearMap.toMatrix f f L=diagonal e := by
    ext i j
    rw [LinearMap.toMatrix_apply,h,map_smul,Module.Basis.repr_self]
    by_cases E : i=j
    · subst j
      simp
    · simp [E]
  have nc : LinearMap.toMatrix c.toBasis c.toBasis L =
      P * (LinearMap.toMatrix f f L) * Q := by
    unfold P Q
    rw [←LinearMap.toMatrix_id_eq_basis_toMatrix,←LinearMap.toMatrix_id_eq_basis_toMatrix,
      ←LinearMap.toMatrix_comp,←LinearMap.toMatrix_comp]
    simp
  have exactRows : r102RealOrthogonalRows c L=φ (LinearMap.toMatrix c.toBasis c.toBasis L) := by
    ext i j
    change ((c.repr (L (c j)) i:ℝ):ℂ) =
      ((LinearMap.toMatrix c.toBasis c.toBasis L i j:ℝ):ℂ)
    rw [LinearMap.toMatrix_apply,c.coe_toBasis_repr_apply]
    rfl
  have eDiag : φ (diagonal e)=diagonal (fun i=>(e i:ℂ)) := by
    ext i j
    by_cases E : i=j <;> simp [φ,RingHom.mapMatrix_apply,Matrix.map_apply,E]
  rw [exactRows,nc,d,map_mul,map_mul,eDiag]
  rfl


end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_finite_trace_rows

#print axioms SK.PhysicalRenewal.Mehl.r102_gauge_finite_shared_diagonalization
