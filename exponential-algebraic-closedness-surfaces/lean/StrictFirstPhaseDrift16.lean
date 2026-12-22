module
public import StrictFirstSliceCollar16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Freeze15.Rows
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)(c:ℂ)(B:Rows k n)
theorem phase_drift {ρ:ℝ}(rp:0<ρ)(U:Set (Vec 3))
    (hol:∀z∈U,z 0≠0→‖z 0‖≤1→∀s∈ball (0:ℂ) (4*ρ),∀r,AnalyticAt ℂ (phase w c z B r) s)
    (cap:∀r:Row k,∃K>0,∀z∈U,z 0≠0→‖z 0‖≤1→∀s∈ball (0:ℂ) (4*ρ),‖phase w c z B r s‖≤K*(‖z 0‖^w.a)⁻¹)
    (S:Finset (Row k)):
    ∃K>0,∀ᶠL:ℝ in atTop,∀z∈U,z 0≠0→‖z 0‖≤1→lineLog z=L→∀s:ℂ,‖s‖≤exp (-K*L)→
      ∀r∈S,(phase w c z B r s).re≤(phase w c z B r 0).re+1:=by
  classical
  choose d dp up using cap
  let C:=1+∑r:↥S,d r.val
  have dt:0≤∑r:↥S,d r.val:=Finset.sum_nonneg fun r _=>(dp _).le
  have cp:0<C:=by dsimp only [C];linarith
  have dq(r)(hr:r∈S):d r≤C:=by
    have j:=Finset.single_le_sum (f:=fun i:↥S=>d i.val) (fun i _=>(dp _).le) (Finset.mem_univ (⟨r,hr⟩:↥S))
    dsimp only [C];linarith
  obtain ⟨K,kp,cmp⟩:=pole_to_log (m:=w.a) (C:=2*C/ρ) (by positivity)
  have tend:Tendsto (fun L:ℝ=>exp (K*L)) atTop atTop:=tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop kp)
  refine ⟨K,kp,?_⟩;filter_upwards [tend.inv_tendsto_atTop.eventually (gt_mem_nhds rp)] with L bound
  intro z hz nz ts zz s hs r hr
  have ss:‖s‖≤(exp (K*L))⁻¹:=by simpa only [neg_mul,exp_neg] using hs
  have inside:s∈ball (0:ℂ) ρ:=by simpa using ss.trans_lt bound
  let f:=phase w c z B r
  have an:AnalyticOnNhd ℂ f (ball (0:ℂ) (2*ρ)):=fun x hx=>hol z hz nz ts x (ball_subset_ball (by linarith) hx) r
  have bd(x)(hx:x∈ball (0:ℂ) (2*ρ)):‖f x‖≤C/‖z 0‖^w.a:=by
    rw [div_eq_mul_inv];exact (up r z hz nz ts x (ball_subset_ball (by linarith) hx)).trans (mul_le_mul_of_nonneg_right (dq r hr) (by positivity))
  have diff(x)(hx:x∈ball (0:ℂ) ρ):‖fderiv ℂ f x‖≤exp (K*L):=by
    have raw:=EACJensen16.OldGrowth.bounded_derivative rp an bd x hx
    apply raw.trans;rw [show 2*(C/‖z 0‖^w.a)/ρ=(2*C/ρ)/‖z 0‖^w.a by ring,←zz];exact cmp z nz ts
  have d:‖f s-f 0‖≤exp (K*L)*‖s‖:=by
    simpa only [sub_zero] using (convex_ball (0:ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(an x (ball_subset_ball (by linarith) hx)).differentiableAt) diff (mem_ball_self rp) inside
  have e:exp (K*L)*‖s‖≤1:=by
    calc _≤exp (K*L)*(exp (K*L))⁻¹:=mul_le_mul_of_nonneg_left ss (exp_pos _).le
         _=1:=mul_inv_cancel₀ (exp_pos _).ne'
  have s':=(Complex.re_le_norm (f s-f 0)).trans (d.trans e)
  change (f s).re≤(f 0).re+1;rw [Complex.sub_re] at s';linarith
end EAC.ResultI.Weighted15.Leaf16.First
end

