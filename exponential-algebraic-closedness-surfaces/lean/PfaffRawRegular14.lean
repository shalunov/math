module
public import PfaffTilt14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
variable {d : ℕ}
def residualFn (e:Bool) (a b:Poly d) (z:Space d) := eval z b-value e (eval z a)
theorem residual_smooth (e:Bool) (a b:Poly d) : ContDiff ℝ 1 (residualFn e a b) := by
  cases e
  · exact (eval_smooth b).sub (Real.contDiff_arctan.comp (eval_smooth a))
  exact (eval_smooth b).sub (Real.contDiff_exp.comp (eval_smooth a))
def rawMap (e:Fin d→Bool) (a b:Fin d→Poly d) (z:Space d) : Space d := fun i=>residualFn (e i) (a i) (b i) z
def rawRows (e:Fin d→Bool) (a b:Fin d→Poly d) (h:Space d) (i:Fin d) : Constraint d := .leaf (e i) (a i) (b i-C (h i))
def mult (e:Bool) (a:Poly d) (z:Space d) := if e then Real.exp (-(eval z a)) else 1
theorem mult_smooth (e:Bool) (a:Poly d) : ContDiff ℝ 1 (mult e a) := by
  cases e
  · exact contDiff_const
  exact Real.contDiff_exp.comp (eval_smooth a).neg
theorem raw_identity (e:Fin d→Bool) (a b:Fin d→Poly d) (h:Space d) (i:Fin d) (z:Space d) :
    (rawRows e a b h i).integral z = (residualFn (e i) (a i) (b i) z-h i)*mult (e i) (a i) z := by
  cases E:e i
  · simp [rawRows,Constraint.integral,residualFn,level,value,mult,E];ring
  simp [rawRows,Constraint.integral,residualFn,level,value,mult,E,Real.exp_neg];field_simp;ring

theorem raw_regular (e:Fin d→Bool) (a b:Fin d→Poly d) (z:Space d) (h:Space d)
    (hit:rawMap e a b z=h) (reg:(fderiv ℝ (rawMap e a b) z).det≠0) :
    eval z (jacobian (rawRows e a b h)) ≠ 0 := by
  let Q:=rawRows e a b h
  let A : Matrix (Fin d) (Fin d) ℝ := fun i j=>eval z ((Q i).row j)
  have mat : eval z (jacobian Q)=A.det := (eval z).map_det _
  rw [show rawRows e a b h=Q from rfl,mat]
  intro zero
  obtain ⟨v,non,ann⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  have gv : fderiv ℝ (rawMap e a b) z v=0 := by
    have sm : ContDiff ℝ 1 (rawMap e a b) := contDiff_pi.mpr fun i=>residual_smooth _ _ _
    funext i
    let c := fun t:ℝ=>z+t • v
    have c0 : c 0=z := by simp [c]
    have dc : HasDerivAt c v 0 := by
      apply hasDerivAt_pi.mpr;intro j
      simpa [c] using ((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (z j)
    have dh := ((sm.differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 dc)
    have rr := (hasDerivAt_pi.mp dh i).sub_const (h i)
    have dm := (((mult_smooth (e i) (a i)).differentiable (by simp) (c 0)).hasFDerivAt.comp_hasDerivAt 0 dc)
    have r0 : rawMap e a b (c 0) i=h i := c0 ▸ congrFun hit i
    have p := (rr.mul dm)
    have eq : (fun t=>(rawMap e a b (c t) i-h i)*mult (e i) (a i) (c t))=(fun t=>(Q i).integral (c t)) :=
      funext fun t=>(raw_identity e a b h i (c t)).symm
    have ann' : pairing (Q i).row (c 0) v=0 := c0 ▸ congrFun ann i
    have both := (show HasDerivAt (fun t=>(Q i).integral (c t)) _ 0 by rw [←eq];exact p).unique ((Q i).primitive dc)
    have aa : pairing (Q i).row z v=0 := congrFun ann i
    simp only [Function.comp_apply,c0,congrFun hit i,sub_self,zero_mul,add_zero,aa,mul_zero] at both
    exact (mul_eq_zero.mp both).resolve_right (by cases E:e i <;> simp [mult,E])
  apply non
  have ker : (fderiv ℝ (rawMap e a b) z).toLinearMap.ker=⊥ := by
    by_contra ne;apply reg;exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ne
  exact (LinearMap.ker_eq_bot.mp ker) (gv.trans (map_zero _).symm)
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
