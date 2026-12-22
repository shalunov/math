module
public import PfaffManyJets14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
open Lift14
variable {I:Type} {d m n:ℕ}
def axis (e:Fin m→Bool) (j:Fin m→Fin d) (i:Fin m) : Atom I (d+m) :=
  ⟨e i,X ((j i).castAdd m),X (i.natAdd d)⟩
def rawAxis (e:Fin m→Bool) (j:Fin m→Fin d) (i:Fin m) : Constraint (d+m) :=
  .leaf (e i) (X ((j i).castAdd m)) (X (i.natAdd d))
theorem axis_at (e:Fin m→Bool) (j:Fin m→Fin d) (i:Fin m) (q:I→ℝ) :
    ((axis e j i).row).instanceAt q=rawAxis e j i := by simp [axis,Atom.row,TConstraint.instanceAt,specialise,rawAxis]
theorem axis_slope (e:Bool) (i j:Fin n) (z v:Space n)
    (ann:pairing (Constraint.leaf e (X j) (X i)).row z v=0) : v i=num e (z i)/den e (z j)*v j := by
  let L:=Constraint.leaf e (X j) (X i)
  let c:=Lift14.line z v
  have hd:=Lift14.line_d z v
  have hh:=level_deriv e (hasDerivAt_pi.mp hd j) (hasDerivAt_pi.mp hd i)
  have pr:=L.primitive hd
  have same : (fun t=>L.integral (c t))=(fun t=>level e (c t j) (c t i)) := by
    funext t;simp [L,Constraint.integral]
  have eq := (show HasDerivAt (fun t=>L.integral (c t)) _ 0 by rw [same];exact hh).unique pr
  simp only [Lift14.line0,show pairing L.row z v=0 from ann,mul_zero] at eq
  have ff:form e (z j) (z i) (v j) (v i)=0 := (mul_eq_zero.mp eq).resolve_left (scale_ne e _)
  cases e
  · simp only [form,Bool.false_eq_true,ite_false] at ff
    simp only [num,den,Bool.false_eq_true,ite_false];field_simp;linarith
  simp only [form,ite_true] at ff
  simp [num,den];linarith

set_option maxHeartbeats 1200000 in
theorem regular (e:Fin m→Bool) (j:Fin m→Fin d) (P:Fin d→Poly (d+m))
    (E:Space d→Space d) (hE:Differentiable ℝ E) (w:Space d→ℝ) (hw:Differentiable ℝ w)
    (l x:Space d) (nz:w x≠0) (hit:E x=l) (reg:(fderiv ℝ E x).det≠0)
    (sub:∀y i,eval (lift e j y) (P i)=w y*(E y i-l i)) :
    eval (lift e j x) (jacobian (stack m (rawAxis e j) (fun i=>.polynomial (P i))))≠0 := by
  let Q:=stack m (rawAxis e j) (fun i=>.polynomial (P i))
  let z:=lift e j x
  let A:Matrix (Fin (d+m)) (Fin (d+m)) ℝ:=fun i k=>eval z ((Q i).row k)
  have mat:eval z (jacobian Q)=A.det := (eval z).map_det _
  change eval z (jacobian Q)≠0;rw [mat];intro h
  obtain ⟨v,non,ann⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨grows,prows⟩:= (all_stack (rawAxis e j) (fun i=>Constraint.polynomial (P i)) (fun row=>pairing row.row z v=0)).mp (fun i=>congrFun ann i)
  let u : Space d:=source v
  have eq : v=velocity e j x u := by
    funext k;cases k using Fin.addCases with
    | left i=>exact (Fin.append_left u _ i).symm
    | right i=>
      have slope:=axis_slope _ _ _ z v (grows i)
      simpa [z,lift,velocity,source,u] using slope
  have kill : fderiv ℝ E x u=0 := by
    funext i
    let c:=Lift14.line x u
    have cp:=poly_deriv (P i) (lift_d e j (line_d x u))
    have de:=(hE (c 0)).hasFDerivAt.comp_hasDerivAt 0 (line_d x u)
    have dw:=(hw (c 0)).hasFDerivAt.comp_hasDerivAt 0 (line_d x u)
    have other:=dw.mul ((hasDerivAt_pi.mp de i).sub_const (l i))
    have id : (fun t=>eval (lift e j (c t)) (P i))=(fun t=>w (c t)*(E (c t) i-l i)) := by funext t;exact sub (c t) i
    have both:=cp.unique (show HasDerivAt (fun t=>eval (lift e j (c t)) (P i)) _ 0 by rw [id];exact other)
    have ax:pairing (fun k=>pderiv k (P i)) (lift e j x) (velocity e j x u)=0 := eq ▸ prows i
    simp only [Function.comp_apply,c,line0,congrFun hit i,sub_self,mul_zero,zero_add,ax] at both
    exact (mul_eq_zero.mp both.symm).resolve_left nz
  have ker:(fderiv ℝ E x).toLinearMap.ker=⊥ := by by_contra ne;apply reg;exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ne
  have uz:u=0 := (LinearMap.ker_eq_bot.mp ker) (kill.trans (map_zero _).symm)
  apply non;rw [eq,uz];funext k;cases k using Fin.addCases <;> simp [velocity,Fin.append_left,Fin.append_right]
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Many14
end
