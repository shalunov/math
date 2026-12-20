module
public import SKAllHankel
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
open Matrix
variable {m : ℕ}

abbrev Block (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

theorem strict_spectrum {A : Block m} (h : A.PosDef) :
    ∃ (U : Block m) (d : Fin m → ℝ), U * star U = 1 ∧ (∀ i, 0 < d i) ∧
      A = U * diagonal d * star U := by
  refine ⟨h.1.eigenvectorUnitary,h.1.eigenvalues,h.1.eigenvectorUnitary.property.2,
    h.eigenvalues_pos,?_⟩
  have e := h.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  exact e

theorem strict_factor {A : Block m} (h : A.PosDef) :
    ∃ R : Block m, IsUnit R ∧ A = R * star R := by
  obtain ⟨U,d,_,p,e⟩ := strict_spectrum h
  let D := diagonal (fun i => Real.sqrt (d i))
  have a : star D = D := by rw [Matrix.star_eq_conjTranspose,diagonal_conjTranspose,star_trivial]
  have b : D * D = diagonal d := by
    unfold D
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (p i).le)
  have eq : A = (U * D) * star (U * D) := by rw [star_mul,a,← mul_assoc,mul_assoc U D D,b,e]
  exact ⟨_,isUnit_of_mul_isUnit_left (eq ▸ h.isUnit),eq⟩

theorem strict_pencil {A B : Block m} (ha : A.PosDef) (hb : B.PosDef) :
    ∃ (V : Block m) (d : Fin m → ℝ), IsUnit V ∧ (∀ i, 0 < d i) ∧
      A = V * star V ∧ B = V * diagonal d * star V := by
  obtain ⟨R,u,e⟩ := strict_factor ha
  have i := mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp u)
  have p := (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (Matrix.isUnit_nonsing_inv_iff.mpr u)).mpr hb
  obtain ⟨U,d,o,v,q⟩ := strict_spectrum p
  refine ⟨R*U,d,u.mul (isUnit_of_mul_isUnit_left (o.symm ▸ isUnit_one)),v,?_,?_⟩
  · rw [star_mul,← mul_assoc,mul_assoc R U,o,mul_one,e]
  · have t := congrArg (fun X => R * X * star R) q
    rw [← mul_assoc,← mul_assoc,i,one_mul,mul_assoc,← star_mul,i,star_one,mul_one] at t
    rw [t,star_mul]
    simp only [mul_assoc]

-- REPORTS
end SK
end
end
#check SK.strict_spectrum
#print axioms SK.strict_spectrum
#check SK.strict_factor
#print axioms SK.strict_factor
#check SK.strict_pencil
#print axioms SK.strict_pencil
