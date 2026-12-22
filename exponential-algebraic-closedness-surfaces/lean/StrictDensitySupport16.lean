module
public import StrictTranslatedDensity16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16.Density
variable {d n:ℕ}

theorem factor_norm (B:Rate n→L[ℝ]Rate d)(j:Branch d n)(Q:Rate n→L[ℝ]ℝ×ℝ)
    (ker:Q.toLinearMap.ker≤j.range)(inv:∀v,B (j v)=v):
    ∃D:ℝ,0≤D ∧ ∀v,‖v-j (B v)‖≤D*‖Q v‖:=by
  let R:Branch n n:=LinearMap.id-j.comp B.toLinearMap
  have rel:Q.toLinearMap.ker≤R.ker:=by
    intro v hv;obtain ⟨x,rfl⟩:=ker hv;exact sub_eq_zero.mpr (congrArg j (inv x).symm)
  let A:Q.toLinearMap.range→ₗ[ℝ]Rate n:=(Q.toLinearMap.ker.liftQ R rel).comp Q.toLinearMap.quotKerEquivRange.symm.toLinearMap
  refine ⟨‖A.toContinuousLinearMap‖,ContinuousLinearMap.opNorm_nonneg _,fun v=>?_⟩
  have eq:A (Q.toLinearMap.rangeRestrict v)=R v:=by
    change (Q.toLinearMap.ker.liftQ R rel) (Q.toLinearMap.quotKerEquivRange.symm ⟨_,_⟩)=_
    rw [LinearMap.quotKerEquivRange_symm_apply_image];rfl
  change ‖R v‖ ≤ _
  rw [←eq];exact A.toContinuousLinearMap.le_opNorm (Q.toLinearMap.rangeRestrict v)

theorem coeff_support (B:Rate n→L[ℝ]Rate d)(j:Branch d n)(Q:Rate n→L[ℝ]ℝ×ℝ)(U:Set (Rate d))
    (ker:Q.toLinearMap.ker≤j.range)(inv:∀v,B (j v)=v)
    {τ:(ℝ×ℝ)→ℝ}{κ:Rate n→ℝ}{R S:ℝ}(rn:0≤R)(sn:0≤S)
    (τs:∀x,τ x≠0→‖x‖≤S)(κs:∀u,κ u≠0→‖u‖≤R):
    ∃r:ℝ,0<r ∧ ∀m ε:ℝ,0<ε→∀z:Rate n,z∉thickening (r*ε) (j '' closure U)→coeff B Q U τ κ m ε z=0:=by
  obtain ⟨D,dn,bd⟩:=factor_norm B j Q ker inv
  refine ⟨R+D*S+1,by positivity,?_⟩
  intro m ε ep z out
  unfold coeff;apply integral_eq_zero_of_ae;filter_upwards with u
  by_contra nz
  have kn:κ u≠0:=left_ne_zero_of_mul nz
  have an:raw B Q U τ m ε (z-ε • u)≠0:=right_ne_zero_of_mul nz
  let x:=z-ε • u
  have xu:B x∈U:=by by_contra h;exact an (if_neg h)
  change raw B Q U τ m ε x ≠ 0 at an
  rw [raw,if_pos xu] at an
  have tn:τ (ε⁻¹ • Q x)≠0:=right_ne_zero_of_mul an
  have nt:=τs _ tn
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ep),←div_eq_inv_mul] at nt
  have diff:dist z x≤ε*R:=by
    rw [dist_eq_norm,show z-x=ε • u by dsimp [x];abel,norm_smul,Real.norm_eq_abs,abs_of_pos ep]
    exact mul_le_mul_of_nonneg_left (κs u kn) ep.le
  apply out;apply mem_thickening_iff.mpr
  refine ⟨j (B x),⟨_,subset_closure xu,rfl⟩,?_⟩
  calc dist z (j (B x)) ≤ dist z x+dist x (j (B x)):=dist_triangle .. 
       _ ≤ ε*R + D*(S*ε):=add_le_add diff (by rw [dist_eq_norm];exact (bd x).trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ ep).mp nt) dn))
       _ < _:=by nlinarith
end EAC.ResultI.StrictCone.Newton16.Density
end
