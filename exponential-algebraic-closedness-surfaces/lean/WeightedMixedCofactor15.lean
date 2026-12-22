module
public import WeightedIntrinsicCutoff15
public import StrictWirtinger15
public import StrictClosedLogForms15
public import StrictNormalCofactor15
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module MeasureTheory MvPolynomial
open scoped ComplexConjugate
namespace EAC.ResultI.Weighted15
open StrictCone (dZ dZ_mul dZ_holo dZ_conj_holo stdVolume axis)
variable {d n r:ℕ}

def hVolume (f:Vec d→Vec r) (x:Vec d):Vec d [⋀^Fin r]→L[ℂ] ℂ:=
  (stdVolume r).compContinuousLinearMap (fderiv ℂ f x)

theorem hVolume_holo {f:Vec d→Vec r} {x:Vec d} (a:AnalyticAt ℂ f x) (v:Fin r→Vec d):
    DifferentiableAt ℂ (fun y=>hVolume f y v) x:=
  (ContinuousAlternatingMap.apply ℂ _ ℂ v).differentiableAt.comp x
    ((differentiableAt_const (stdVolume r)).continuousAlternatingMapCompContinuousLinearMap a.fderiv.differentiableAt)

theorem hVolume_div {f:Vec d→Vec r} {x:Vec d} (a:AnalyticAt ℂ f x) (v:Fin (r+1)→Vec d):
    ∑j,(-1:ℂ)^j.val * fderiv ℂ (fun y=>hVolume f y (j.removeNth v)) x (v j)=0:=by
  have diff:DifferentiableAt ℂ (hVolume f) x:=(differentiableAt_const _).continuousAlternatingMapCompContinuousLinearMap a.fderiv.differentiableAt
  have hd:=extDeriv_pullback (ω:=fun _:Vec r=>stdVolume r) (f:=f) (differentiableAt_const _) a.contDiffAt le_top
  have zero:extDeriv (hVolume f) x=0:=by
    refine hd.trans ?_
    ext z;simp [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have eq:=congrArg (fun A:Vec d [⋀^Fin (r+1)]→L[ℂ] ℂ=>A v) zero
  change extDeriv (hVolume f) x v=0 at eq
  simpa [extDeriv_apply diff] using eq

def mixedBdry (q:Vec d→ℂ) (a:Vec d→Vec r) (b:Vec d→Vec (r+1)) (v:Fin (r+1)→Vec d) (x:Vec d):ℂ:=
  (∑j,(-1:ℂ)^j.val*dZ q x (v j)*hVolume a x (j.removeNth v))*conj (hVolume b x v)

def mixedFlux (q:Vec d→ℂ) (a:Vec d→Vec r) (b:Vec d→Vec (r+1)) (v:Fin (r+1)→Vec d) (j:Fin (r+1)) (x:Vec d):ℂ:=
  q x*hVolume a x (j.removeNth v)*conj (hVolume b x v)

/-- Local complex Stokes for a smooth scalar times arbitrary holomorphic coordinate
wedges, not necessarily immersive, coordinate projections, or logarithms. -/
theorem mixed_divergence (q:Vec d→ℂ) (a:Vec d→Vec r) (b:Vec d→Vec (r+1))
    (v:Fin (r+1)→Vec d) (x:Vec d) (dq:DifferentiableAt ℝ q x) (aa:AnalyticAt ℂ a x) (ab:AnalyticAt ℂ b x):
    ∑j,(-1:ℂ)^j.val*dZ (mixedFlux q a b v j) x (v j)=mixedBdry q a b v x:=by
  let C (j:Fin (r+1)) (y:Vec d):=hVolume a y (j.removeNth v)
  let B (y:Vec d):=hVolume b y v
  have dc (j):DifferentiableAt ℂ (C j) x:=hVolume_holo aa _
  have db:DifferentiableAt ℂ B x:=hVolume_holo ab _
  have dd:DifferentiableAt ℝ (fun y=>conj (B y)) x:=Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x (db.restrictScalars ℝ)
  have dj (j):dZ (mixedFlux q a b v j) x (v j)=(dZ q x (v j)*C j x+q x*fderiv ℂ (C j) x (v j))*conj (B x):=by
    change dZ (fun y=>q y*C j y*conj (B y)) x (v j)=_
    rw [dZ_mul (f:=fun y=>q y*C j y) _ (dq.mul ((dc j).restrictScalars ℝ)) dd,
      dZ_mul _ dq ((dc j).restrictScalars ℝ),dZ_holo _ (dc j),dZ_conj_holo _ db]
    ring
  have div:∑j,(-1:ℂ)^j.val*fderiv ℂ (C j) x (v j)=0:=hVolume_div aa v
  simp_rw [dj]
  calc
    _=(∑j,(-1:ℂ)^j.val*dZ q x (v j)*C j x)*conj (B x)+q x*(∑j,(-1:ℂ)^j.val*fderiv ℂ (C j) x (v j))*conj (B x):=by
      simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro j _;ring
    _=_:=by rw [div];simp [mixedBdry,C,B]

theorem mixedBdry_mul (f g:Vec d→ℂ) (a:Vec d→Vec r) (b:Vec d→Vec (r+1)) (v:Fin (r+1)→Vec d) (x:Vec d)
    (df:DifferentiableAt ℝ f x) (dg:DifferentiableAt ℝ g x):
    mixedBdry (fun y=>f y*g y) a b v x=g x*mixedBdry f a b v x+f x*mixedBdry g a b v x:=by
  unfold mixedBdry
  simp_rw [dZ_mul _ df dg]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j _;ring
end EAC.ResultI.Weighted15
end
