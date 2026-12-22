module
public import WeightedRadialRamp15
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace EAC.ResultI.Weighted15

/-- Admissibility on the logarithmic radial variable for the two integration-by-parts tests. -/
def ShellTest (g:ℝ→ℝ) : Prop := ContDiff ℝ ∞ g ∧ (∃K:ℝ,∀y,|g y|≤K) ∧
  ∃y₀:ℝ,∀y≤y₀,g y=g y₀

def radialWeight {β:ℝ} {j:ℕ} (r:RadialRamp β j) (y:ℝ) : ℝ :=
  Real.exp (∫ x in y..0,shellKappa β (r.a x))

theorem radial_weight_tests {β:ℝ} (bp:0<β) {j:ℕ} (r:RadialRamp β j) :
    let w:=radialWeight r
    ShellTest w ∧ ShellTest (fun y=>r.a y*w y) ∧
    (∀y,HasDerivAt w (-shellKappa β (r.a y)*w y) y) ∧
    (∀y,HasDerivAt (fun x=>r.a x*w x) ((deriv r.a y-r.a y*shellKappa β (r.a y))*w y) y) ∧
    ∀y≤0,1≤w y ∧ w y≤Real.exp (-β*y) := by
  let k:ℝ→ℝ:=fun x=>shellKappa β (r.a x)
  have rate (y:ℝ):0≤k y ∧ k y<β:=⟨(shell_gap bp (r.floor y)).1,(shell_gap bp (r.floor y)).2.1⟩
  have nz (y:ℝ):1+r.a y≠0:=by linarith [r.floor y,(by positivity:0<2/β)]
  have ks:ContDiff ℝ ∞ k:=((contDiff_const.mul r.sm).sub contDiff_const).div (contDiff_const.add r.sm) nz
  let I:ℝ→ℝ:=fun y=>∫ x in y..0,k x
  have dI (y:ℝ):HasDerivAt I (-k y) y:=intervalIntegral.integral_hasDerivAt_left
    (ks.continuous.intervalIntegrable (μ:=volume) y 0) ks.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter ks.continuous.continuousAt
  have sI:ContDiff ℝ ∞ I:=contDiff_infty_iff_deriv.mpr ⟨fun y=>(dI y).differentiableAt,
    (show deriv I= -k from funext fun y=>(dI y).deriv) ▸ ks.neg⟩
  let w:=radialWeight r
  have ws:ContDiff ℝ ∞ w:=Real.contDiff_exp.comp sI
  have wd (y:ℝ):HasDerivAt w (-k y*w y) y:=by
    convert (Real.hasDerivAt_exp (I y)).comp y (dI y) using 1 <;> first | rfl | (change -k y * Real.exp (I y) = _; ring)
  have ad (y:ℝ):HasDerivAt r.a (deriv r.a y) y:=(r.sm.differentiable (by simp)).differentiableAt.hasDerivAt
  have vd (y:ℝ):HasDerivAt (fun x=>r.a x*w x) ((deriv r.a y-r.a y*k y)*w y) y:=by
    convert (ad y).mul (wd y) using 1 <;> ring
  have pos (y:ℝ):0<w y:=Real.exp_pos _
  have wan:Antitone w:=antitone_of_deriv_nonpos (fun y=>(wd y).differentiableAt)
    fun y=>by rw [(wd y).deriv];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (rate y).1) (pos y).le
  obtain ⟨t,tl⟩:=r.low
  have kl (y:ℝ) (h:y≤t):k y=0:=by dsimp [k,shellKappa];rw [tl y h];field_simp [bp.ne'];ring
  have wl (y:ℝ) (h:y≤t):w y=w t:=by
    have zi:(∫ x in y..t,k x)=0:=by
      calc _ = ∫ _ in y..t,(0:ℝ):= intervalIntegral.integral_congr fun x hx=>kl x ((Set.uIcc_of_le h) ▸ hx).2
           _ = 0:=by simp
    have e:=intervalIntegral.integral_add_adjacent_intervals (ks.continuous.intervalIntegrable (μ:=volume) y t)
      (ks.continuous.intervalIntegrable (μ:=volume) t 0)
    rw [zi,zero_add] at e
    exact congrArg Real.exp e.symm
  have wb (y:ℝ):w y≤w t:=by
    rcases le_total y t with h|h;exact (wl y h).le;exact wan h
  have am:Monotone r.a:=monotone_of_deriv_nonneg (fun y=>(ad y).differentiableAt) fun y=>(r.slope y).1
  have ab (y:ℝ):r.a y≤2/β+j:=by
    rcases le_total y (-(j:ℝ)) with h|h
    · simpa [r.plateau _ (le_refl _)] using am h
    · exact (r.plateau _ h).le
  have ap (y:ℝ):0≤r.a y:=(by positivity:0≤2/β).trans (r.floor _)
  refine ⟨⟨ws,⟨w t,fun y=>by rw [abs_of_pos (pos y)];exact wb y⟩,t,wl⟩,
    ⟨r.sm.mul ws,⟨(2/β+j)*w t,fun y=>?_⟩,t,fun y h=>by change r.a y*w y=r.a t*w t; rw [tl y h,tl t le_rfl,wl y h]⟩,wd,vd,?_⟩
  · rw [abs_of_nonneg (mul_nonneg (ap y) (pos y).le)]
    exact mul_le_mul (ab y) (wb y) (pos y).le ((ap y).trans (ab y))
  · intro y h
    change 1≤Real.exp (I y) ∧ Real.exp (I y)≤_
    refine ⟨Real.one_le_exp (intervalIntegral.integral_nonneg_of_forall h fun x=>(rate x).1),Real.exp_le_exp.mpr ?_⟩
    have u:=intervalIntegral.integral_mono_on h (ks.continuous.intervalIntegrable (μ:=volume) y 0)
      (intervalIntegrable_const (b:=0) (a:=y) (μ:=volume) (c:=β)) (fun x _=>(rate x).2.le)
    simpa [I,intervalIntegral.integral_const,smul_eq_mul,mul_comm] using u
end EAC.ResultI.Weighted15
end
