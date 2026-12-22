module
public import WeightedRowYoung15
public import WeightedTimeRowVariation15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

set_option maxHeartbeats 500000 in
/-- Weak Stokes plus positivity: absorption estimate before specializing g. -/
theorem time_derivative_absorption (μ:Measure (Vec (n+1))) (J:Fin (n+1)→Vec (n+1)→ℂ) (li:∀i,LocallyIntegrable (J i) μ) (cl:RowClosed μ J)
    (E:Vec (n+1)→ℝ) (ej:∀ᵐ x ∂μ,J 0 x=(E x:ℂ)) (le':LocallyIntegrable E μ)
    (D:Fin (n+1)→Vec (n+1)→ℝ) (ld:∀i,LocallyIntegrable (D i) μ) (pos:∀i,∀ᵐ x ∂μ,0≤E x ∧ 0≤D i x ∧ ‖J i x‖^2≤E x*D i x)
    (ρ:Vec (n+1)→ℝ) (rs:Smooth (fun x=>(ρ x:ℂ))) (rc:HasCompactSupport ρ) (g:ℝ→ℝ) (gs:ContDiff ℝ ∞ g):
    |∫x,deriv g (timeIm x)*((ρ x)^2*E x) ∂μ|≤
      (1/2)*(∫x,g (timeIm x)^2*((ρ x)^2*E x) ∂μ)+
      (8*((n:ℝ)+1))*(∑i,∫x,‖dz i (fun y=>(ρ y:ℂ)) x‖^2*D i x ∂μ):=by
  let r:=fun x=>(ρ x:ℂ);let u:=fun x=>|g (timeIm x)*ρ x|;let z:=fun i x=>‖dz i r x‖
  have cc:HasCompactSupport r:=rc.comp_left Complex.ofReal_zero
  have rcont:Continuous ρ:=by exact (Complex.continuous_re.comp (show Continuous r from rs.continuous))
  have uc:Continuous u:=((gs.continuous.comp timeIm.continuous).mul rcont).abs
  have uk:HasCompactSupport u:=(HasCompactSupport.mul_left (f:=fun x=>g (timeIm x)) rc).comp_left (abs_zero:|(0:ℝ)|=0)
  have zc (i):Continuous (z i):=(dz_smooth i rs).continuous.norm
  have zk (i):HasCompactSupport (z i):=(compact_dz i _ cc).comp_left (norm_zero:‖(0:ℂ)‖=0)
  have hai:Integrable (fun x=>(u x)^2*E x) μ:=le'.integrable_smul_left_of_hasCompactSupport (g:=fun x=>(u x)^2) (uc.pow 2) (uk.comp_left (g:=fun a:ℝ=>a^2) (show (0:ℝ)^2=0 by norm_num))
  have hbi (i):Integrable (fun x=>(z i x)^2*D i x) μ:=(ld i).integrable_smul_left_of_hasCompactSupport (g:=fun x=>(z i x)^2) ((zc i).pow 2) ((zk i).comp_left (g:=fun a:ℝ=>a^2) (show (0:ℝ)^2=0 by norm_num))
  have ci (i):Integrable (fun x=>2*u x*z i x*‖J i x‖) μ:=by
    have jli:LocallyIntegrable (fun x=>‖J i x‖) μ:=locallyIntegrable_iff.mpr (fun K kc=>((li i).integrableOn_isCompact kc).norm)
    exact jli.integrable_smul_left_of_hasCompactSupport ((continuous_const.mul uc).mul (zc i)) (zk i).mul_left
  have pos' (i):∀ᵐ x ∂μ,0≤u x ∧ 0≤z i x ∧ 0≤‖J i x‖ ∧ 0≤E x ∧ 0≤D i x ∧ ‖J i x‖^2≤E x*D i x:=(pos i).mono fun x hx=>⟨abs_nonneg _,norm_nonneg _,norm_nonneg _,hx⟩
  have b:=young_row_budget μ u E z (fun i x=>‖J i x‖) D
    pos' hai hbi ci
  have e:=time_row_variation μ J li cl E ej ρ rs rc g gs
  apply e.trans
  simpa only [u,z,r,sq_abs,mul_pow,mul_assoc] using b
end EAC.ResultI.Weighted15
end
