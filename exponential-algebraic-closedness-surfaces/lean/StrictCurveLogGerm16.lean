module
public import StrictCurveCrossGerm16
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
@[expose] public section
noncomputable section
open Filter Set Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n:ℕ}
def logGerm (N:Space n) (g:ℂ→Vec n) (x z:ℂ):ℂ:=∑j,(N j:ℂ)*Complex.log (g z j/g x j)
def normalSpeed (N:Space n) (g:ℂ→Vec n) (z:ℂ):ℂ:=∑j,(N j:ℂ)*deriv (fun u=>g u j) z/g z j
theorem logGerm_at (N:Space n) (g:ℂ→Vec n) {x:ℂ} (hx:Torus (g x)):logGerm N g x x=0:=by simp [logGerm,div_self (hx _)]
theorem logGerm_real (N:Space n) (g:ℂ→Vec n) {x z:ℂ} (hx:Torus (g x)) (hz:Torus (g z)):
    (logGerm N g x z).re=pairing N (logvec (g z))-pairing N (logvec (g x)):=by
  simp only [logGerm,pairing,logvec,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr (hz _)) (norm_ne_zero_iff.mpr (hx _)),mul_sub,Finset.sum_sub_distrib]
theorem logGerm_analytic (N:Space n) (g:ℂ→Vec n) {x:ℂ} (an:AnalyticAt ℂ g x) (hx:Torus (g x)):AnalyticAt ℂ (logGerm N g x) x:=by
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul (((analyticAt_pi_iff.mp an i).div analyticAt_const (hx i)).clog (by simp [div_self (hx i)]))
theorem logGerm_speed (N:Space n) (g:ℂ→Vec n) {x:ℂ} (an:AnalyticAt ℂ g x) (hx:Torus (g x)):
     ∀ᶠz in 𝓝 x,deriv (logGerm N g x) z=normalSpeed N g z:=by
  have sectors:∀ᶠz in 𝓝 x,∀j,g z j/g x j∈Complex.slitPlane:=by
    apply eventually_all.mpr;intro j
    apply ((analyticAt_pi_iff.mp an j).continuousAt.div_const _).tendsto.eventually
    apply Complex.isOpen_slitPlane.mem_nhds;rw [div_self (hx j)];exact Complex.one_mem_slitPlane
  filter_upwards [sectors,(isOpen_analyticAt ℂ g).eventually_mem an] with z slit gz
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro j _
  have d:=((Complex.hasDerivAt_log (slit j)).comp z ((analyticAt_pi_iff.mp gz j).differentiableAt.hasDerivAt.div_const (g x j))).const_mul (N j:ℂ)
  have nz:g z j≠0:=by intro h;have ss:=slit j;simp [h] at ss
  change HasDerivAt (fun y=>(N j:ℂ)*Complex.log (g y j/g x j)) _ z at d
  convert d using 1
  rw [inv_div];field_simp [hx j,nz]
end EAC.ResultI.Phase15
end
