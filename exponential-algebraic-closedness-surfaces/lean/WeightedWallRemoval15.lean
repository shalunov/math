module
public import WeightedCaccioppoli15
public import WeightedTimeAbsorption15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

/-- Vanishing of the transversal wall curvature of the time diagonal,
for genuine compact smooth tests (not analytic tests). -/
def ZeroWallCurvature (μ:Measure (Vec (n+1))) (E:Vec (n+1)→ℝ):Prop:=
  ∀ρ:Vec (n+1)→ℝ,Smooth (fun x=>(ρ x:ℂ))→HasCompactSupport ρ→
    Tendsto (fun m=>∫x,thinKernel absKernel (Fan.width m) (timeIm x)*((ρ x)^2*E x) ∂μ) atTop (𝓝 0)

theorem time_energy_of_curvature (μ:Measure (Vec (n+1))) (J:Fin (n+1)→Vec (n+1)→ℂ) (li:∀i,LocallyIntegrable (J i) μ) (cl:RowClosed μ J)
    (E:Vec (n+1)→ℝ) (ej:∀ᵐ x ∂μ,J 0 x=(E x:ℂ)) (eli:LocallyIntegrable E μ)
    (D:Fin (n+1)→Vec (n+1)→ℝ) (ld:∀i,LocallyIntegrable (D i) μ) (pos:∀i,∀ᵐ x ∂μ,0≤E x ∧ 0≤D i x ∧ ‖J i x‖^2≤E x*D i x)
    (zero:ZeroWallCurvature μ E):LocallyIntegrable (fun x=>E x/|timeIm x|^2) μ:=by
  apply locallyIntegrable_iff.mpr;intro K ck
  obtain ⟨ρ,rs,rc,_,ones⟩:=compact_plateau K ck
  let W:=fun x=>(ρ x)^2*E x
  have wp:∀ᵐ x ∂μ,0≤W x:=(pos 0).mono fun x hx=>mul_nonneg (sq_nonneg _) hx.1
  have rcont:Continuous ρ:=Complex.continuous_re.comp rs.continuous
  have mi (h:ℝ→ℝ) (hc:Continuous h):Integrable (fun x=>h (timeIm x)*W x) μ:=by
    have zz:HasCompactSupport (fun x=>(ρ x)^2):=rc.comp_left (g:=fun a:ℝ=>a^2) (show (0:ℝ)^2=0 by norm_num)
    have b:=eli.integrable_smul_left_of_hasCompactSupport ((hc.comp timeIm.continuous).mul (rcont.pow 2)) zz.mul_left
    simpa only [smul_eq_mul,Pi.mul_apply,Pi.pow_apply,Function.comp_def,mul_assoc,W] using b
  have lim:=zero ρ rs rc
  have ig:=log_energy_integrable μ timeIm W wp mi lim _ (time_derivative_absorption μ J li cl E ej eli D ld pos ρ rs rc)
  exact ig.integrableOn.congr_fun (fun x hx=>by simp [W,ones x hx]) ck.measurableSet

/-- For a general positive closed matrix density, removing its entire
real-time wall preserves each weak closedness equation. Does not ask for
zero measure on the wall or a decomposition as two particular potentials. -/
theorem off_wall_matrix_closed (μ:Measure (Vec (n+1))) (M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ) (D:Fin (n+1)→Vec (n+1)→ℝ)
    (li:∀i j,LocallyIntegrable (M i j) μ) (ld:∀i,LocallyIntegrable (D i) μ)
    (cl:∀j,RowClosed μ (fun i=>M i j)) (diag:∀i,∀ᵐ x ∂μ,M i i x=(D i x:ℂ))
    (pos:∀i j,∀ᵐ x ∂μ,0≤D i x ∧ 0≤D j x ∧ ‖M i j x‖^2≤D i x*D j x) (zero:ZeroWallCurvature μ (D 0)):
    ∀j,RowClosed (μ.restrict {x|timeIm x≠0}) (fun i=>M i j):=by
  have e:=time_energy_of_curvature μ (fun i=>M i 0) (fun i=>li i 0) (cl 0) (D 0) (diag 0) (ld 0) D ld
    (fun i=>(pos i 0).mono fun x hx=>⟨hx.2.1,hx.1,mul_comm (D i x) (D 0 x) ▸ hx.2.2⟩) zero
  intro j;exact row_restrict_of_energy μ (fun i=>M i j) (fun i=>li i j) (cl j) (D 0) (D j) (ld j) e (pos 0 j)

end EAC.ResultI.Weighted15
end
