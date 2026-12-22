module
public import WeightedAngularMeasure15
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace EAC.ResultI.Weighted15

theorem compact_derivative_zero (g:ℝ→ℝ) (gc:ContDiff ℝ 1 g) (hc:HasCompactSupport g):
    (∫x,deriv g x)=0:=by
  have ig:Integrable (deriv g):=gc.continuous_deriv_one.integrable_of_hasCompactSupport hc.deriv
  rw [←integral_add_compl (μ:=volume) (s:=Iic (0:ℝ)) measurableSet_Iic ig,compl_Iic,
    hc.integral_Iic_deriv_eq gc,hc.integral_Ioi_deriv_eq gc,add_neg_cancel]

theorem compact_unit_test : ∃g:ℝ→ℝ,ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    (∀x,0≤g x) ∧ (∫x,g x)=1 ∧ (∫x,deriv g x)=0:=by
  let f:ℝ→ℝ:=fun x=>Real.smoothTransition (1-x^2)
  have fs:ContDiff ℝ ∞ f:=Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have fc:HasCompactSupport f:=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
    intro x hx
    by_contra bad
    have b:1-x^2≤0:=by
      rcases lt_or_ge x (-1) with h|h
      · nlinarith [mul_nonneg (by linarith:0≤-1-x) (by linarith:0≤1-x)]
      · have hi:1<x:=lt_of_not_ge fun le=>bad ⟨h,le⟩
        nlinarith [mul_nonneg (by linarith:0≤x-1) (by linarith:0≤x+1)]
    exact hx (Real.smoothTransition.zero_of_nonpos b)
  have fp:0≤f:=fun x=>Real.smoothTransition.nonneg _
  have nz:f 0≠0:=by simp [f]
  let A:=∫x,f x
  have ap:0<A:=fs.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero fc fp nz
  let g:ℝ→ℝ:=fun x=>A⁻¹*f x
  have gs:ContDiff ℝ ∞ g:=contDiff_const.mul fs
  have gh:HasCompactSupport g:=fc.mul_left (f:=fun _=>A⁻¹)
  exact ⟨g,gs,gh,fun x=>mul_nonneg (inv_nonneg.mpr ap.le) (fp x),
    (integral_const_mul _ _).trans (inv_mul_cancel₀ ap.ne'),compact_derivative_zero g (gs.of_le (by simp)) gh⟩

/-- Cutoffs explicitly normalized for the shell density: the radial derivative
of the test contributes precisely minus β, the derivative of the real-time cutoff zero. -/
theorem shell_compact_cutoffs (β:ℝ):
  ∃χ ξ:ℝ→ℝ,ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧
     (∀x,0≤χ x ∧ 0≤ξ x) ∧ (∫s,χ s*Real.exp (β*s))=1 ∧
     (∫s,deriv χ s*Real.exp (β*s))= -β ∧ (∫r,ξ r)=1 ∧ (∫r,deriv ξ r)=0:=by
  obtain ⟨g,sm,hc,pos,unit,dzero⟩:=compact_unit_test
  let χ:ℝ→ℝ:=fun x=>g x*Real.exp (-β*x)
  have cs:ContDiff ℝ ∞ χ:=sm.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have cc:HasCompactSupport χ:=hc.mul_right (f':=fun x=>Real.exp (-β*x))
  have inv (y:ℝ):Real.exp (-β*y)*Real.exp (β*y)=1:=by rw [←Real.exp_add];simp
  have base (y:ℝ):χ y*Real.exp (β*y)=g y:= by dsimp [χ];rw [mul_assoc,inv,mul_one]
  have der (y:ℝ):deriv χ y*Real.exp (β*y)=deriv g y-β*g y:=by
    have dp:HasDerivAt (fun x:ℝ=>Real.exp (-β*x)) (Real.exp (-β*y)*(-β)) y:=by
      convert (Real.hasDerivAt_exp _).comp y ((hasDerivAt_id y).const_mul (-β)) using 1 <;> simp <;> rfl
    have dg:HasDerivAt g (deriv g y) y:=(sm.differentiable (by simp)).differentiableAt.hasDerivAt
    rw [show deriv χ y=_ from (dg.mul dp).deriv];linear_combination (deriv g y-β*g y)*inv y
  have gI:=sm.continuous.integrable_of_hasCompactSupport hc (μ:=volume)
  have dI:Integrable (deriv g):=(sm.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv
  refine ⟨χ,g,cs,cc,sm,hc,fun y=>⟨mul_nonneg (pos y) (Real.exp_pos _).le,pos y⟩,?_,?_,unit,dzero⟩
  · simpa only [base] using unit
  · simp only [der];rw [integral_sub dI (gI.const_mul β),integral_const_mul,dzero,unit];ring
end EAC.ResultI.Weighted15
end
