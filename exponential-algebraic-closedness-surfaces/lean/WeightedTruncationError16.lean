module
public import WeightedTestedCut16
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real ComplexConjugate
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
/-- Truncation error is charged *only* to the genuine deep sublevel on
the true normalized chart; the coefficient is independent of every chart,
function, scale, threshold, and test. -/
theorem truncation_error :
  ∃K:ℝ,1≤K ∧ ∀{f:ℂ→ℂ}{c:ℂ}{R:ℝ}{χ:ℂ→ℝ}
    (_:AnalyticOnNhd ℂ f (closedBall c R))
    (_:∀z∈closedBall c R,meromorphicOrderAt f z≠⊤)
    (_:ContDiff ℝ 2 χ)(_ : HasCompactSupport χ)
    (_:tsupport χ⊆ball c R)(a:ℝ),
    |(2*π)*(∑u∈bank f c R,(orderAt f c R u:ℝ)*χ u)-
        (∫z,testLap χ z*cutPotential a f z)| ≤
      K*(∫z in {w|w∈tsupport χ ∧ ‖f w‖≤exp (a+1)},|testFlux χ f z|):=by
  obtain ⟨K,lo,k⟩:=cutFactor_bounded
  refine ⟨K,lo,?_⟩;intro f c R χ an non sc ss inner a
  have sp:=tested_divisor an non (sc.of_le (by decide)) ss inner
  have cp:=tested_cut a sc ss (an.mono (inner.trans ball_subset_closedBall))
  let T:=testFlux χ f
  let H:=fun z=>cutFactor a f z*T z-T z
  let S:= {w|w∈tsupport χ ∧ ‖f w‖≤exp (a+1)}
  have hh:Integrable H:=cp.2.1.sub sp.1
  have no(z)(out:z∉S):H z=0:=by
    by_cases v:z∈tsupport χ
    · have up:exp (a+1)<‖f z‖:=lt_of_not_ge fun b=>out ⟨v,b⟩
      simp [H,cutFactor_high up]
    · simp [H,T,testFlux,fderiv_of_notMem_tsupport ℝ v]
  have equ:(2*π)*(∑u∈bank f c R,(orderAt f c R u:ℝ)*χ u)-
        (∫z,testLap χ z*cutPotential a f z)=∫z,H z:=by
    dsimp only [H,T];rw [integral_sub cp.2.1 sp.1,cp.2.2,sp.2];ring
  rw [equ,←setIntegral_eq_integral_of_forall_compl_eq_zero no]
  calc
    _≤∫z in S,|H z|:=abs_integral_le_integral_abs
    _≤∫z in S,K*|T z|:=by
      apply integral_mono hh.abs.integrableOn (sp.1.abs.const_mul K).integrableOn
      intro z
      change |H z|≤K*|T z|
      rw [show H z=(cutFactor a f z-1)*T z by dsimp [H];ring,abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (k a f z) (abs_nonneg _)
    _=_:=integral_const_mul ..
end EAC.ResultI.Weighted15.Divisor16
end
