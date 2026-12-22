module
public import ECCountAngleIntegral16
public import WeightedTestedDivisor16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric MvPolynomial
open scoped ComplexConjugate Function ENNReal
namespace EAC.ResultI.Weighted15
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 Wronskian16
variable {m p n b k:ℕ}
theorem density_flux (f:Vec m→ℝ)(χ:ℂ→Vec m)(g:ℂ→ℂ)(z:ℂ)(hf:DifferentiableAt ℝ f (χ z))(hc:DifferentiableAt ℝ χ z):
    angleDensity (fderiv ℝ f (χ z)) χ g z=|Divisor16.testFlux (f∘χ) g z|:=by
  let t:ℂ:=(g z)⁻¹*deriv g z
  have eq:conj t=t.re • (1:ℂ)-t.im • Complex.I:=by apply Complex.ext <;> simp
  unfold Divisor16.testFlux
  rw [fderiv_comp _ hf hc]
  have w:logDeriv g z=t:=by rw [logDeriv_apply,div_eq_inv_mul]
  rw [w,eq,map_sub,map_smul,map_smul];unfold angleDensity crossRead
  change |_*((t*Complex.I).im)-_*((t*(1:ℂ)).im)|=|_|
  simp [Complex.mul_im,smul_eq_mul,mul_comm]

theorem mixed_smooth (j:Axes m)(k:ℂ)(χ:ℂ→Vec m)(g:ℂ→ℂ)(Ω:Set ℂ)
    (c:AnalyticOnNhd ℂ χ Ω)(a:AnalyticOnNhd ℂ g Ω)(h:∀z∈Ω,k*g z∈Complex.slitPlane):
    ContDiffOn ℝ 1 (mixedAxis j k χ g) Ω:=by
  intro z hz
  have x:ContDiffAt ℝ 1 χ z:=(c z hz).contDiffAt.restrict_scalars ℝ
  have w:ContDiffAt ℂ 1 (fun z=>k*g z) z:=contDiffAt_const.mul (a z hz).contDiffAt
  have l:ContDiffAt ℝ 1 (fun z=>Complex.log (k*g z)) z:=by simpa only [Function.comp_def] using ((Complex.contDiffAt_log (x:=k*g z) (h z hz)).comp z w).restrict_scalars ℝ
  have θ:ContDiffAt ℝ 1 (fun z=>Complex.arg (k*g z)) z:=by simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using Complex.imCLM.contDiff.contDiffAt.comp z l
  have y:ContDiffAt ℝ 1 (axisCov j.1 j.2∘χ) z:=(axisCov j.1 j.2).contDiff.contDiffAt.comp z x
  rw [show mixedAxis j k χ g=realPair (axisCov j.1 j.2∘χ) (fun z=>Complex.arg (k*g z)) from angle_pair_chart ..]
  exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z (y.prodMk θ)).contDiffWithinAt

variable {V:Set (Point n)}{w:WeightedContact V}{ε:ℝ}{U:Set (ℂ×Vec 2)}{O:Set (Vec 3)}{H:Rows b n}{L:ℕ}{c a:Fin b→Fin p}
variable {F:Fin k→MvPolynomial (Vars p 3 n b) ℂ}{G:MvPolynomial (Vars p 3 n b) ℂ}
variable {I:Type}[Countable I]{t:ℂ}{y:Vec 2}{q:Vec p}{χ:I→ℂ→Vec 3}{Ω parts:I→Set ℂ}
theorem physical_arg_bound (rot:ℂ)(B:Axes 3→ℕ)
    (est:∀e:Axes 3,LocalAreaBudget w ε U O H L c a F G (anglePair e.1 (axisPhase e.2) rot) (B e))
    (A:ScaleParts (ε:=ε) (U:=U) (O:=O) (w:=w) (H:=H) (L:=L) (c:=c) (a:=a) (F:=F) t y q χ Ω parts)
    (g:I→ℂ→ℂ)(gEq:∀i z,g i z=value (jointPhysical w) H c a q (χ i z) G)
    (ca:∀i,AnalyticOnNhd ℂ (χ i) (Ω i))(ga:∀i,AnalyticOnNhd ℂ (g i) (Ω i))
    (slit:∀i,∀z∈Ω i,rot*g i z∈Complex.slitPlane)
    (f:Vec 3→ℝ)(fd:∀i,∀z∈parts i,DifferentiableAt ℝ f (χ i z))(K:ℝ)(Kp:0≤K)
    (fb:∀i,∀z∈parts i,‖fderiv ℝ f (χ i z)‖≤K)(z₀:Vec 3)(r:ℝ)
    (inB:∀i,∀z∈parts i,‖χ i z-z₀‖≤r):
    (∑'i,∫⁻z in parts i,ENNReal.ofReal |Divisor16.testFlux (f∘χ i) (g i) z|)≤
      ENNReal.ofReal K*(∑e:Axes 3,(B e:ℝ≥0∞))*(ENNReal.ofReal (2*r)*ENNReal.ofReal (2*Real.pi)):=by
  classical
  have sm(e i):ContDiffOn ℝ 1 (mixedAxis e rot (χ i) (g i)) (Ω i):=mixed_smooth e rot _ _ _ (ca i) (ga i) (slit i)
  have D(i)(z)(hz:z∈parts i):DifferentiableAt ℝ (χ i) z:=((ca i z (A.charts.sub i hz)).contDiffAt (n:=1)).restrict_scalars ℝ |>.differentiableAt one_ne_zero
  have atG(i)(z)(hz:z∈parts i):DifferentiableAt ℂ (g i) z:=(ga i z (A.charts.sub i hz)).differentiableAt
  have bound:=angle_integral χ g Ω parts A.charts.op A.charts.mes A.charts.sub _ K Kp fb rot atG D (fun i z hz=>slit i z (A.charts.sub i hz)) sm
  have eq(i):(∫⁻z in parts i,ENNReal.ofReal (angleDensity (fderiv ℝ f (χ i z)) (χ i) (g i) z))=∫⁻z in parts i,ENNReal.ofReal |Divisor16.testFlux (f∘χ i) (g i) z|:=
    setLIntegral_congr_fun (A.charts.mes i) (fun z hz=>congrArg ENNReal.ofReal (density_flux _ _ _ _ (fd i z hz) (D i z hz)))
  simp_rw [eq] at bound
  apply bound.trans
  rw [mul_assoc];apply mul_le_mul_right;rw [Finset.sum_mul]
  apply Finset.sum_le_sum;intro e _
  let obs:=observeAt (jointPhysical w) H c a q G (anglePair e.1 (axisPhase e.2) rot)
  have ee(i):mixedAxis e rot (χ i) (g i)=obs∘χ i:=by funext z;simp [obs,observeAt,mixedAxis,gEq]
  simp_rw [ee]
  apply coord_arg_area (est e) A obs rfl (fun i=>ee i ▸ sm e i) ((axisPhase e.2*z₀ e.1).re) r
  intro i z hz
  have v:= (norm_le_pi_norm (χ i z-z₀) e.1).trans (inB i z hz)
  rw [←Complex.sub_re,←mul_sub]
  apply (Complex.abs_re_le_norm _).trans
  have nu:‖axisPhase e.2‖=1:=by cases e.2 <;> simp [axisPhase]
  simpa only [norm_mul,nu,one_mul,Pi.sub_apply] using v
end EAC.ResultI.Weighted15
end

