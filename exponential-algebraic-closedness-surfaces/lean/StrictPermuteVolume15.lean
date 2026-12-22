module
public import StrictStratumFrame15
public import StrictCompactResidue15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

/-- Pullback of local coordinates puts any chosen divisor in the first
slot without changing the logarithmic volume except for orientation. -/
def permCoords (e:Equiv.Perm (Fin d)) : Vec d →L[ℂ] Vec d :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (R:=ℂ) (e j))
@[simp] theorem permCoords_at (e:Equiv.Perm (Fin d)) (x:Vec d) (i) : permCoords e x i = x (e i) := rfl
@[simp] theorem permCoords_rev (e:Equiv.Perm (Fin d)) (x:Vec d) : permCoords e.symm (permCoords e x) = x := by ext; simp

theorem permuted_jacobian (e:Equiv.Perm (Fin d)) (C:Rows n d) (u:Fin n→Vec d→ℂ)
    (x:Vec d) (du:∀i,DifferentiableAt ℂ (u i) x) :
    cornerJac (fun i j=>C i (e j)) (fun i=>u i ∘ permCoords e.symm) (permCoords e x) =
      (cornerJac C u x).submatrix id e := by
  have act (j) : permCoords e.symm (permCoords e x * Pi.single j 1) = x * Pi.single (e j) 1 := by
    ext k
    by_cases hk:k=e j
    · subst k;simp
    · have h : e.symm k ≠ j := fun a=>hk (by simpa using congrArg e a)
      simp [h,hk]
  ext i j
  have hi : DifferentiableAt ℂ (u i) (permCoords e.symm (permCoords e x)) := by simpa using du i
  simp only [cornerJac,Matrix.submatrix_apply,Function.comp_apply,id_eq,
    (hi.hasFDerivAt.comp (permCoords e x) (permCoords e.symm).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,
    permCoords_rev,act]

theorem permuted_volume (P:Matrix (Fin d) (Fin n) ℂ) (e:Equiv.Perm (Fin d)) (C:Rows n d)
    (u:Fin n→Vec d→ℂ) (x:Vec d) (du:∀i,DifferentiableAt ℂ (u i) x) :
    normedVolume P (fun i j=>C i (e j)) (fun i=>u i ∘ permCoords e.symm) (permCoords e x) =
      (Equiv.Perm.sign e : ℤ) * normedVolume P C u x := by
  unfold normedVolume
  rw [permuted_jacobian e C u x du]
  have eq : P * (cornerJac C u x).submatrix id e = (P*cornerJac C u x).submatrix id e := by ext; rfl
  rw [eq,Matrix.det_permute']

theorem normed_nonzero_column (P:Matrix (Fin d) (Fin n) ℂ) (C:Rows n d) (u:Fin n→Vec d→ℂ)
    (x:Vec d) (j:Fin d) (z:x j=0) (v:normedVolume P C u x ≠ 0) :
    P *ᵥ (fun i=>(C i j:ℂ)) ≠ 0 := by
  have e : x * Pi.single j 1 = 0 := by ext k;by_cases h:k=j <;> simp [h,z]
  have col (i) : cornerJac C u x i j = (C i j:ℂ) := by simp [cornerJac,e]
  intro h
  apply v
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  change (∑ l,P i l * cornerJac C u x l j) = 0
  simp_rw [col]
  exact congrFun h i

end EAC.ResultI.StrictCone
end
