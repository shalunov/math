module
public import StrictAngularFlat16
public import OrdinaryShellInputs16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace EAC.ResultI.Weighted15.Shell16
open StrictCone.Newton16
variable {n:ℕ}
theorem norm_lower (r:Vec n→ℝ) (sm:∀z≠0,ContinuousAt r z)
    (hom:∀z≠0,∀c:ℝ,0<c→ r ((c:ℂ) • z)=Real.log c+r z):
    ∃m:ℝ,∀z≠0,m+Real.log ‖z‖≤r z:=by
  let S:=sphere (0:Vec n) 1
  have sn:∀z∈S,z≠0:=by intro z hz h;subst z;simpa [S] using hz
  have ct:ContinuousOn r S:=fun z hz=>(sm z (sn _ hz)).continuousWithinAt
  obtain ⟨m,hm⟩:=(isCompact_sphere (0:Vec n) 1).bddBelow_image ct
  refine ⟨m,?_⟩;intro z zn
  let c:=‖z‖⁻¹
  have np:=norm_pos_iff.mpr zn
  have cp:0<c:=inv_pos.mpr np
  have ns:(c:ℂ) •z∈S:=by
    change dist _ 0=1;rw [dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
    exact inv_mul_cancel₀ np.ne'
  have b:=hm (Set.mem_image_of_mem r ns)
  rw [hom z zn c cp,show Real.log c= -Real.log ‖z‖ from Real.log_inv _] at b;linarith

/-- One additive constant in the actual homogeneous radius normalizes ALL
of the physical support to the half-line y≤0, even close to the singular
spatial center. -/
theorem ordinary_growth_shift (Q:OrdinaryShellInputs n)(p:ℂ){ε:ℝ}(ep:0<ε):
    ∃shift:ℝ,∀x∈Q.μ.support,x∈goodCylinder n→
      shellY (spatialRadius (fun _=>1) p ε 1 1 shift) (logLinear timeIm) x≤0:=by
  let r:=flatRadius (n:=n) (fun _=>1) p ε 1 1
  have sm z (nz:z≠0):ContinuousAt r z:=(flat_radius_smooth _ p ep 1 1 nz).continuousAt
  have hom z(nz:z≠0)(c:ℝ)(cp:0<c):r ((c:ℂ) • z)=Real.log c+r z:=by
    have h:=flat_radius_scale (n:=n) (fun _=>1) (fun _=>1) 1 (by decide) (fun i=>rfl) p (c:ℂ) (Complex.ofReal_ne_zero.mpr cp.ne') ep 1 nz
    have eq:weightScale (fun _:Fin n=>1) (c:ℂ) z=(c:ℂ) • z:=by ext i;simp [weightScale,smul_eq_mul]
    simpa [r,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp] using h
  obtain ⟨m,mb⟩:=norm_lower r sm hom
  obtain ⟨c,_,bd⟩:=Q.growth
  let C:=max c 1
  have cp:0<C:=lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨Real.log C-m,?_⟩;intro x hx good
  have np:=norm_pos_iff.mpr good.1
  have log:=Real.log_le_log (abs_pos.mpr good.2) ((bd x hx).trans (mul_le_mul_of_nonneg_right (le_max_left c 1) np.le))
  change Real.log |timeIm x|≤Real.log (C*‖tailVec x‖) at log
  rw [Real.log_abs,Real.log_mul cp.ne' np.ne'] at log
  change Real.log (timeIm x)-(r (tailVec x)+(Real.log C-m))≤0
  linarith [mb _ good.1]
end EAC.ResultI.Weighted15.Shell16
end
