module
public import WeightedFrameRebase15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
open StrictCone (axis)
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem realTrace_branch {S:Set (Vec n)} {π:Vec n→Vec 2} {v:Vec 2} (D:FiberFrame S π v) (s:D.J)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (f:Vec n→ℝ) (fn:∀x,0≤f x) (a b:ℝ):
    f (D.g s v)*(chartMixed A B a b (D.g s) v).toReal≤surfaceTraceR S π f A B a b v:=by
  rw [surfaceTraceR,frameTrace_eq _ (fun z g h gh=>by rw [gh.self_of_nhds,chartMixed_local A B a b z g h gh]) D]
  exact Finset.single_le_sum (f:=fun o:D.J=>f (D.g o v)*(chartMixed A B a b (D.g o) v).toReal)
    (fun _ _=>mul_nonneg (fn _) ENNReal.toReal_nonneg) (Finset.mem_univ s)

theorem inverse_jac_weight (φ H:Vec 2→Vec 2) (w:Vec 2) (a:DifferentiableAt ℂ φ w)
    (b:DifferentiableAt ℂ H (φ w)) (inv:H ∘ φ=ᶠ[𝓝 w]id):
    |(fderiv ℝ φ w).det| * ‖(fderiv ℂ H (φ w)).det‖^2=1:=by
  have eq:=inv.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp w b a,fderiv_id] at eq
  have z:=congrArg (fun m:Vec 2→L[ℂ]Vec 2=>m.det) eq
  change LinearMap.det ((fderiv ℂ H (φ w)).toLinearMap.comp (fderiv ℂ φ w).toLinearMap)=LinearMap.det LinearMap.id at z
  rw [LinearMap.det_comp,LinearMap.det_id] at z
  have norm:=congrArg (fun m:ℂ=>‖m‖) z
  rw [norm_mul,norm_one] at norm
  rw [complex_jacobian_sq φ a,←mul_pow,mul_comm,norm,one_pow]

/-- Pointwise coordinate change for every primitive-cone pair, even when
the original cycle uses an unrelated prescribed polynomial projection. -/
theorem rebased_lower {S:Set (Vec n)} {π:Vec n→Vec 2} {v:Vec 2} (F:FiberFrame S π v) (s:F.J)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (i j:I) (k l:J) (φ:Vec 2→Vec 2) (w:Vec 2)
    (hit:φ w=v) (aφ:DifferentiableAt ℂ φ w) (inv:projected (edgePolys A B i j k l) (F.g s) ∘ φ=ᶠ[𝓝 w]id)
    (f:Vec n→ℝ) (fn:∀x,0≤f x) (fx:f (F.g s v)=1) {a:ℝ} (ap:0<a) (c b:ℝ)
    (hi:∀z,imaginary A z (F.g s v) ≤ imaginary A i (F.g s v)+c*a) (hj:∀z,imaginary A z (F.g s v) ≤ imaginary A j (F.g s v)+c*a)
    (hk:∀z,imaginary B z (F.g s v) ≤ imaginary B k (F.g s v)+b*a) (hl:∀z,imaginary B z (F.g s v) ≤ imaginary B l (F.g s v)+b*a):
    ((Real.exp (-c)/(Fintype.card I:ℝ))^2/(2*a))*((Real.exp (-b)/(Fintype.card J:ℝ))^2/(2*a)) ≤
    |(fderiv ℝ φ w).det| * surfaceTraceR S π f A B a a v:=by
  subst v
  let d:=fderiv ℂ (F.g s) (φ w)
  let P:=edgePolys A B i j k l
  have ag:=F.good.self_of_nhds.1 s
  have jac:=inverse_jac_weight φ (projected P (F.g s)) w aφ (projected_analytic P ag).differentiableAt inv
  rw [minor_jac A B i j k l (F.g s) (φ w) ag.differentiableAt] at jac
  have one:=mixed_one_pair A B ap ap (F.g s (φ w)) (d (axis 0)) (d (axis 1)) i j k l c b hi hj hk hl
  have le:=realTrace_branch F s A B f fn a a
  rw [fx,one_mul,chartMixed,ENNReal.toReal_ofReal (mixed_nonneg A B ap ap ..)] at le
  have z:=mul_le_mul_of_nonneg_left (one.trans le) (abs_nonneg (fderiv ℝ φ w).det)
  let N:=((Real.exp (-c)/(Fintype.card I:ℝ))^2/(2*a))*((Real.exp (-b)/(Fintype.card J:ℝ))^2/(2*a))
  let J0:=|(fderiv ℝ φ w).det|
  let H:=‖edgeMinor A B i j k l (d (axis 0)) (d (axis 1))‖^2
  change J0*H=1 at jac
  change J0*(N*H)≤_ at z
  change N≤_
  have id:J0*(N*H)=N:=by calc J0*(N*H)=N*(J0*H):=by ring
                        _=_:=by rw [jac,mul_one]
  rwa [id] at z
end EAC.ResultI.Weighted15.Fan
end
