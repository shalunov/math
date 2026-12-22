module
public import StrictFourAbsIdentity16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan
variable {n e:ℕ}
theorem cycle_abs_limit {S:Set (Vec (n+1))}(pr:ClosedPrime S)(up:¬AtLeast S id (e+1))
    (π:Vec (n+1)→Vec e)(p q:Fin e→Normal14.BP (n+1))(h:Vec (n+1)→ℂ)(hc:Continuous h)(hs:HasCompactSupport h):
    Tendsto (fun m=>cycleCoeff S π p q (fun y=>absWall (width m) y*h y)) atTop
      (𝓝 (cycleCoeff S π p q (fun y=>timeAbs y*h y))):=by
  obtain ⟨C,cn,bd⟩:=cycleCoeff_sup_bound S pr up π p q (tsupport h) hs
  obtain ⟨M,ub⟩:=hs.exists_bound_of_continuousOn hc.continuousOn
  let D:=max 0 M
  have bn (y):‖h y‖≤D:=by
    by_cases yes:y∈tsupport h
    · exact (ub _ yes).trans (le_max_right ..)
    · rw [image_eq_zero_of_notMem_tsupport yes,norm_zero];exact le_max_left ..
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds
    (show Tendsto (fun m=>2*width m*D*C) atTop (𝓝 0) by simpa using ((width_lim.const_mul 2).mul_const D).mul_const C) (fun _=>norm_nonneg _)
  intro m;dsimp only;rw [←cycleCoeff_sub S pr up π p q (fun y=>absWall (width m) y*h y) (fun y=>timeAbs y*h y) ((absWall_smooth _).continuous.mul hc) (timeAbs_cont.mul hc) hs.mul_left hs.mul_left]
  apply bd
  · exact mul_nonneg (mul_nonneg (by norm_num) (width_pos _).le) (le_max_left ..)
  · intro y;change ‖absWall _ y*h y-timeAbs y*h y‖≤_;rw [←sub_mul,norm_mul]
    apply mul_le_mul _ (bn y) (norm_nonneg _) (mul_nonneg (by norm_num) (width_pos _).le)
    change ‖((absApprox _ (timeIm y):ℝ):ℂ)-((|timeIm y|:ℝ):ℂ)‖≤_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact absApprox_error (width_pos m) _
  · intro y no;simp [image_eq_zero_of_notMem_tsupport no]
theorem four_abs_limit {S:Set (Vec (n+1))}(pr:ClosedPrime S)(up:¬AtLeast S id 4)
    (π:Vec (n+1)→Vec 3){F:FourField (n+1)}(sm:∀i j k l,Smooth (F i j k l))
    (f:Vec (n+1)→ℂ)(fs:Smooth f)(fc:HasCompactSupport f):
    Tendsto (fun m=>fourHessian S π F (absWall (width m)) f) atTop (𝓝 (fourHessian S π F timeAbs f)):=by
  apply tendsto_finsetSum _;intro t _;apply tendsto_finsetSum _;intro s _
  let g:=leviCoeff s.2.2 t.2.2 f
  have z:=cycle_abs_limit pr up π (triBank s.2.2 s.2.1 s.1) (triBank t.2.2 t.2.1 t.1)
    (fun y=>g y*F s.2.1 s.1 t.2.1 t.1 y) ((leviCoeff_smooth _ _ fs).continuous.mul ((sm ..).continuous)) (leviCoeff_compact _ _ fc).mul_right
  simpa only [mul_left_comm,mul_comm,mul_assoc,g] using z
end EAC.ResultI.StrictCone.Newton16
end
