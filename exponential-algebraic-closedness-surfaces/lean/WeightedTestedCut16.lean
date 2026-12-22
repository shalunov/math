module
public import WeightedCutJet16
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real ComplexConjugate
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
def dir (h:ℂ→ℝ)(v:ℂ)(z:ℂ):ℝ:=fderiv ℝ h z v
def testLap (χ:ℂ→ℝ)(z:ℂ):ℝ:=dir (dir χ 1) 1 z+dir (dir χ Complex.I) Complex.I z
theorem local_mul_integrable {p u:ℂ→ℝ}(pc:Continuous p)(ps:HasCompactSupport p)
    (cu:∀z∈tsupport p,ContinuousAt u z):Integrable (fun z=>p z*u z):=by
  have c:Continuous (p*u):=continuous_of_tsupport (fun z hz=>pc.continuousAt.mul (cu z (tsupport_mul_subset_left hz)))
  exact c.integrable_of_hasCompactSupport ps.mul_right
theorem test_by_parts {p u:ℂ→ℝ}(pc:ContDiff ℝ 1 p)(ps:HasCompactSupport p)
    (cu:∀z∈tsupport p,ContDiffAt ℝ 1 u z)(v:ℂ):
    Integrable (fun z=>dir p v z * u z) ∧ Integrable (fun z=>p z*dir u v z) ∧
    (∫z,dir p v z*u z)= -(∫z,p z*dir u v z):=by
  have dsc:Continuous (dir p v):=(pc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have a:=local_mul_integrable dsc (ps.fderiv_apply ℝ v) (u:=u) (fun z hz=>(cu z (tsupport_fderiv_apply_subset ℝ v hz)).continuousAt)
  have b:=local_mul_integrable pc.continuous ps (u:=dir u v) (fun z hz=>((cu z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  have c:=local_mul_integrable pc.continuous ps (fun z hz=>(cu z hz).continuousAt)
  refine ⟨a,b,?_⟩
  have eq:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume) a b c (fun z _=>pc.differentiable one_ne_zero z) (fun z hz=>(cu z hz).differentiableAt one_ne_zero)
  change (∫z,fderiv ℝ p z v*u z)= -(∫z,p z*fderiv ℝ u z v)
  rw [eq,neg_neg]
theorem tested_cut {χ:ℂ→ℝ}{f:ℂ→ℂ}(a:ℝ)(sc:ContDiff ℝ 2 χ)(ss:HasCompactSupport χ)
    (hol:AnalyticOnNhd ℂ f (tsupport χ)):
    Integrable (fun z=>testLap χ z*cutPotential a f z) ∧
    Integrable (fun z=>cutFactor a f z*testFlux χ f z) ∧
    (∫z,testLap χ z*cutPotential a f z)= -(∫z,cutFactor a f z*testFlux χ f z):=by
  have dc(v):ContDiff ℝ 1 (dir χ v):=(sc.contDiff_fderiv_apply (m:=1) (by decide)).comp (contDiff_id.prodMk contDiff_const)
  have ib(v):=test_by_parts (dc v) (ss.fderiv_apply ℝ v)
    (u:=cutPotential a f) (fun z hz=>(cut_jet a (hol z (tsupport_fderiv_apply_subset ℝ v hz))).1) v
  have x:=ib 1;have y:=ib Complex.I
  have ef(z):dir χ 1 z*dir (cutPotential a f) 1 z+dir χ Complex.I z*dir (cutPotential a f) Complex.I z=cutFactor a f z*testFlux χ f z:=by
    by_cases hz:z∈tsupport χ
    · have j:=(cut_jet a (hol z hz)).2;let q:=logDeriv f z
      have de:conj q=q.re • (1:ℂ)-q.im • Complex.I:=by apply Complex.ext <;> simp
      change _=cutFactor a f z*(fderiv ℝ χ z (conj q))
      rw [de,map_sub,map_smul,map_smul];simp only [dir,j,mul_one,Complex.mul_I_re,smul_eq_mul];dsimp [q];ring
    · simp [dir,testFlux,fderiv_of_notMem_tsupport ℝ hz]
  have el(z):dir (dir χ 1) 1 z*cutPotential a f z+dir (dir χ Complex.I) Complex.I z*cutPotential a f z=testLap χ z*cutPotential a f z:=(add_mul ..).symm
  refine ⟨(x.1.add y.1).congr (ae_of_all _ el),(x.2.1.add y.2.1).congr (ae_of_all _ ef),?_⟩
  simp_rw [←el,←ef];rw [integral_add x.1 y.1,integral_add x.2.1 y.2.1,x.2.2,y.2.2];ring
end EAC.ResultI.Weighted15.Divisor16
end
