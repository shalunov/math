module
public import PfaffGraphJet14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
variable {d:ℕ}
def eqRows (e f:Bool) (a b:Poly d) (P:Fin d→Poly (d+2)) : Fin (d+2)→Constraint (d+2) :=
  Fin.cons (.leaf e (up a) (X 0)) (Fin.cons (.leaf f (up b) (X (0:Fin (d+1)).succ)) (fun i=>.polynomial (P i)))
theorem project_d (z v:Space (d+2)) : HasDerivAt (fun s=>base (line z v s)) (base v) 0 :=
  hasDerivAt_pi.mpr fun i=>hasDerivAt_pi.mp (line_d z v) (idx i)
theorem leaf_slope (e:Bool) (p:Poly d) (j:Fin (d+2)) (z v:Space (d+2))
    (ann:pairing (Constraint.leaf e (up p) (X j)).row z v=0) :
    v j=num e (z j)/den e (eval (base z) p)*pairing (fun i=>pderiv i p) (base z) (base v) := by
  let L:=Constraint.leaf e (up p) (X j)
  have hd:=poly_deriv p (project_d z v)
  have hy:=hasDerivAt_pi.mp (line_d z v) j
  have first:=level_deriv e hd hy
  have orig:=L.primitive (line_d z v)
  have same : (fun s=>L.integral (line z v s))=(fun s=>level e (eval (base (line z v s)) p) (line z v s j)) := by
    funext s;simp [L,Constraint.integral,eval_up]
  have derivs := (show HasDerivAt (fun s=>L.integral (line z v s)) _ 0 by rw [same];exact first).unique orig
  simp only [line0,show pairing L.row z v=0 from ann,mul_zero] at derivs
  have ff := (mul_eq_zero.mp derivs).resolve_left (scale_ne _ _)
  cases e
  · simp only [form,Bool.false_eq_true,ite_false] at ff
    simp only [num,den,Bool.false_eq_true,ite_false];field_simp;linarith
  simp only [form,ite_true] at ff
  simp [num,den];linarith

/-- Restricting an ambient polynomial system to two primitive function graphs
has the correct contact determinant whenever its actual restricted map is a
nonzero scalar multiple of a regular level equation. -/
theorem lift_regular (e f:Bool) (a b:Poly d) (P:Fin d→Poly (d+2))
    (E:Space d→Space d) (hE:Differentiable ℝ E) (w:Space d→ℝ) (hw:Differentiable ℝ w)
    (l x:Space d) (nz:w x≠0) (hit:E x=l) (reg:(fderiv ℝ E x).det≠0)
    (sub:∀y i,eval (graph e f a b y) (P i)=w y*(E y i-l i)) :
    eval (graph e f a b x) (jacobian (eqRows e f a b P))≠0 := by
  let Q:=eqRows e f a b P
  let z:=graph e f a b x
  let A: Matrix (Fin (d+2)) (Fin (d+2)) ℝ := fun i j=>eval z ((Q i).row j)
  have mat : eval z (jacobian Q)=A.det := (eval z).map_det _
  change eval z (jacobian Q)≠0;rw [mat];intro h
  obtain ⟨v,non,ann⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
  have ann' (j) : pairing (Q j).row z v=0 := congrFun ann j
  let u:=base v
  have v0 := leaf_slope e a 0 z v (ann' 0)
  have v1 := leaf_slope f b (0:Fin (d+1)).succ z v (ann' (0:Fin (d+1)).succ)
  have eq : v=vect e f a b x u := by
    funext i;cases i using Fin.cases with
    | zero=>exact v0
    | succ i=>cases i using Fin.cases with
      | zero=>exact v1
      | succ i=>rfl
  have vanish : fderiv ℝ E x u=0 := by
    funext i
    let c:=line x u
    have cp:=poly_deriv (P i) (graph_deriv e f a b (line_d x u))
    have de:=(hE (c 0)).hasFDerivAt.comp_hasDerivAt 0 (line_d x u)
    have dw:=(hw (c 0)).hasFDerivAt.comp_hasDerivAt 0 (line_d x u)
    have other:=dw.mul ((hasDerivAt_pi.mp de i).sub_const (l i))
    have id : (fun t=>eval (graph e f a b (c t)) (P i))=(fun t=>(w (c t))*(E (c t) i-l i)) := by
      funext t;exact sub _ _
    have both := cp.unique (show HasDerivAt (fun t=>eval (graph e f a b (c t)) (P i)) _ 0 by rw [id];exact other)
    have ax : pairing (fun j=>pderiv j (P i)) (graph e f a b x) (vect e f a b x u)=0 := eq ▸ ann' (idx i)
    simp only [Function.comp_apply,c,line0,congrFun hit i,sub_self,mul_zero,zero_add,ax] at both
    exact (mul_eq_zero.mp both.symm).resolve_left nz
  have ker : (fderiv ℝ E x).toLinearMap.ker=⊥ := by
    by_contra ne;apply reg;exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ne
  have uz : u=0 := (LinearMap.ker_eq_bot.mp ker) (vanish.trans (map_zero _).symm)
  apply non;rw [eq,uz]
  funext i;cases i using Fin.cases with
  | zero=>simp [vect,pairing]
  | succ i=>cases i using Fin.cases with
    | zero=>simp [vect,pairing]
    | succ i=>rfl
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
end
