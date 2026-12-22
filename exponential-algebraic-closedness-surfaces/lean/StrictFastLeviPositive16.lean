module
public import StrictFastPlaneTransfer16
public import StrictFastCurvatureBudget16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan StrictCone StrictCone.Freeze15
variable {n:ℕ}{V:Set (Point n)}{J:Type*}[Fintype J][Nonempty J]
theorem slow_psh (w:WeightedContact V)(A:J→Row n){ε:ℝ}(ep:0<ε){x:Plane}(xm:pairVec x∈w.O)
    (b:Vec 2→ℝ)(bo:b=ᶠ[𝓝 (pairVec x)]1)(v:Plane):
    0≤curveLevi ((fun q=>b q*localHeight w A ε q)∘pairVec) x v:=by
  let h:=localHeight w A ε
  let g:=fun q=>b q*h q
  have eq:g=ᶠ[𝓝 (pairVec x)]h:=bo.mono fun q e=>by dsimp [g];rw [e];exact one_mul _
  have sm:ContDiffAt ℝ 2 h (pairVec x):=(local_smooth w A ε xm).of_le (by simp)
  have sg:ContDiffAt ℝ 2 g (pairVec x):=sm.congr_of_eventuallyEq eq
  have smp:ContDiffAt ℝ 2 pairVec x:=by apply contDiffAt_pi.mpr;intro i;fin_cases i;exact contDiffAt_fst;exact contDiffAt_snd
  have s:ContDiffAt ℝ 2 (g∘pairVec) x:=sg.comp x smp
  have back:=selfLevi s v
  rw [levi_linear g x v v sg,levi_germ eq,show h=potential (imaginary (rotRows A)) ε ∘sheet w from rfl,levi_pullback (sheet_analytic w xm) ((potential_smooth _ _).contDiffAt.of_le (by simp))] at back
  let K:=imaginary (rotRows A)
  let q:=sheet w (pairVec x);let u:=fderiv ℂ (sheet w) (pairVec x) (pairVec v)
  have re:=congrArg Complex.re back
  change (levi4 (potential K ε) q u u).re=curveLevi (g∘pairVec) x v at re
  rw [←re];simp only [levi4,add_re,ofReal_re,I_mul_re,ofReal_im,neg_zero,add_zero]
  exact add_nonneg (hessian_psd K ep q u) (hessian_psd K ep q (I•u))
theorem coeff_smooth (c:ℂ){χ:Plane→ℝ}(cs:ContDiff ℝ ∞ χ)(j:Fin 4):ContDiff ℝ ∞ (fun x=>coeff c χ x j):=by
  have h:ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)):=(cs.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  have bils(a b:Plane):ContDiff ℝ ∞ (fun p=>bil χ p a b):=by unfold bil;fun_prop
  have xs(a b:Plane):ContDiff ℝ ∞ (fun p=>cross χ p a b):=(bils a b).add (bils b a)
  have ls(v:Plane):ContDiff ℝ ∞ (fun p=>curveLevi χ p v):=levi_smooth cs v
  let a:Plane:=(1,0);let b:Plane:=(-c,1)
  fin_cases j
  · exact (ls a).sub (ls b)
  · exact (((ls b).div_const 2).add ((xs a b).div_const 4)).sub ((xs (I•a) b).div_const 4)
  · exact (((ls b).div_const 2).sub ((xs a b).div_const 4)).sub ((xs (I•a) b).div_const 4)
  · exact (xs (I•a) b).div_const 2
theorem coeff_off (c:ℂ){χ:Plane→ℝ}{x:Plane}(nx:x∉tsupport χ)(j:Fin 4):coeff c χ x j=0:=by
  have e:χ=ᶠ[𝓝 x]0:=notMem_tsupport_iff_eventuallyEq.mp nx
  have b(a b:Plane):bil χ x a b=0:=by rw [bil,e.fderiv (𝕜:=ℝ) |>.fderiv_eq];simp
  have cr(a b':Plane):cross χ x a b'=0:=by rw [cross,b,b,zero_add]
  fin_cases j <;>simp [coeff,levi_off nx,cr]
theorem coeff_compact (c:ℂ){χ:Plane→ℝ}(cc:HasCompactSupport χ)(j:Fin 4):HasCompactSupport (fun x=>coeff c χ x j):=
  HasCompactSupport.intro' cc (isClosed_tsupport _) (fun _ nx=>coeff_off c nx j)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end


