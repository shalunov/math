module
public import WeightedFullPositivity15
public import WeightedPolarCode15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
theorem row_add_left (M:Fin n→Fin n→ℂ) (u w v:Vec n):rowForm M (u+w) v=rowForm M u v+rowForm M w v:=by
  simp [rowForm,add_mul,Finset.sum_add_distrib]
theorem row_add_right (M:Fin n→Fin n→ℂ) (u v w:Vec n):rowForm M u (v+w)=rowForm M u v+rowForm M u w:=by
  simp [rowForm,mul_add,add_mul,Finset.sum_add_distrib]
theorem row_smul_left (M:Fin n→Fin n→ℂ) (c:ℂ) (u v:Vec n):rowForm M (c • u) v=c*rowForm M u v:=by
  simp [rowForm,smul_eq_mul,mul_assoc,Finset.mul_sum]
theorem row_smul_right (M:Fin n→Fin n→ℂ) (c:ℂ) (u v:Vec n):rowForm M u (c • v)=conj c*rowForm M u v:=by
  simp only [rowForm,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
theorem row_affine (M:Fin n→Fin n→ℂ) (u v:Vec n) (c:ℂ):rowForm M (u+c • v) (u+c • v)=
    rowForm M u u+conj c*rowForm M u v+c*rowForm M v u+(c*conj c)*rowForm M v v:=by
  simp only [row_add_left,row_add_right,row_smul_left,row_smul_right];ring

theorem row_hermitian (M:Fin n→Fin n→ℂ) (pos:∀v,PositiveValue (rowForm M v v)) (u v:Vec n):
    rowForm M v u=conj (rowForm M u v):=by
  have im (c:ℂ):=(pos (u+c • v)).1
  have r:=im 1;have i:=im Complex.I
  rw [row_affine] at r i
  simp only [map_one,one_mul,Complex.conj_I,mul_neg,Complex.I_mul_I,neg_neg,Complex.add_im,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,mul_zero,zero_mul,mul_one,one_mul,neg_one_mul,add_zero,zero_add,(pos u).1,(pos v).1] at r i
  apply Complex.ext <;>simp only [Complex.conj_re,Complex.conj_im] <;>linarith

theorem row_gram (M:Fin n→Fin n→ℂ) (pos:∀v,PositiveValue (rowForm M v v)) (u v:Vec n):
    ‖rowForm M u v‖^2≤(rowForm M u u).re*(rowForm M v v).re:=by
  apply minor_of_rat_quadratic _ _ _ (pos v).2
  intro a b
  let c:ℂ:=⟨a,b⟩
  have g:=(pos (u+c • v)).2
  rw [row_affine,row_hermitian M pos u v] at g
  simpa only [quadReal,pair_quad_re,c] using g
end EAC.ResultI.Weighted15
end
