module
public import StrictTamePhase15
public import StrictChowFreeze15
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped Asymptotics
namespace EAC.ResultI.Phase15
open StrictCone.Freeze15 Count.HP.Uniform
variable {d:ℕ}

/-- Pulling a genuine pole along the moving center keeps its precise complex leading
coefficient; the center need not remain fixed in the transverse parameters. -/
theorem pole_asymptotic (a u:Vec (d+1)→ℂ) (x:Vec (d+1)) (j:ℕ)
    (fact:OrderUnit a x (-((j+1:ℕ):ℤ)) u) (p:ℝ→Vec (d+1)) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) :
    u x≠0 ∧Tendsto (fun t:ℝ=>a (p t)/(t:ℂ)^(j+1)) atTop (𝓝 (u x)) := by
  refine ⟨fact.2.1,(fact.1.continuousAt.tendsto.comp lim).congr' ?_⟩
  filter_upwards [lim.eventually fact.2.2,time,eventually_gt_atTop (0:ℝ)] with t eq ts tp
  have nz:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr tp.ne'
  rw [eq (ts.trans_ne (inv_ne_zero nz)),ts,zpow_neg,zpow_natCast,inv_pow,inv_inv]
  field_simp
  rfl

theorem real_part_div (z:ℂ) (r:ℝ):(z/(r:ℂ)).re=z.re/r:=by
  simp [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_re]
theorem imag_part_div (z:ℂ) (r:ℝ):(z/(r:ℂ)).im=z.im/r:=by
  simp [div_eq_mul_inv,←Complex.ofReal_inv,Complex.mul_im]

/-- A nonzero complex pole whose real part is O(log R) has a nonzero imaginary leading
coefficient of the SAME positive order. This is the moving-path O2 → phase input. -/
theorem imaginary_lead (f:ℝ→ℂ) (j:ℕ) {c:ℂ} (nz:c≠0)
    (lead:Tendsto (fun t:ℝ=>f t/(t:ℂ)^(j+1)) atTop (𝓝 c))
    (logbound:(fun t=>(f t).re)=O[atTop] Real.log) :
    c.re=0 ∧ c.im≠0 ∧ Tendsto (fun t:ℝ=>(f t).im/t^(j+1)) atTop (𝓝 c.im) := by
  have little:(fun t=>(f t).re)=o[atTop] (fun t:ℝ=>t^(j+1)):=by
    have h:=logbound.trans_isLittleO (isLittleO_log_rpow_atTop (by positivity : 0<((j+1:ℕ):ℝ)))
    simpa only [Real.rpow_natCast] using h
  have rl:=Complex.continuous_re.continuousAt.tendsto.comp lead
  have il:=Complex.continuous_im.continuousAt.tendsto.comp lead
  have re:Tendsto (fun t:ℝ=>(f t).re/t^(j+1)) atTop (𝓝 c.re):=by
    simpa only [Function.comp_def,←Complex.ofReal_pow,real_part_div] using rl
  have rz:=tendsto_nhds_unique re little.tendsto_div_nhds_zero
  refine ⟨rz,fun im=>nz (Complex.ext rz im),?_⟩
  simpa only [Function.comp_def,←Complex.ofReal_pow,imag_part_div] using il
end EAC.ResultI.Phase15
end
