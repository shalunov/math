module
public import WeightedCanonicalTruncation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MeromorphicOn MeromorphicAt
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem pl_all {g:ℂ→ℂ}{c:ℂ}{R:ℝ}{χ:ℂ→ℝ}(an:AnalyticOnNhd ℂ g (closedBall c R))
    (sc:ContDiff ℝ 1 χ)(ss:HasCompactSupport χ)(inside:tsupport χ⊆ball c R):
    Integrable (testFlux χ g) ∧(∫z,testFlux χ g z)= -(2*Real.pi)*(∑t∈bank g c R,(orderAt g c R t:ℝ)*χ t):=by
  by_cases nz:∃w∈closedBall c R,g w≠0
  · obtain ⟨w,wd,wn⟩:=nz;exact tested_divisor an (disc_nonident an (convex_closedBall c R).isPreconnected wd wn) sc ss inside
  have zero(z)(zd:z∈closedBall c R):g z=0:=by by_contra n;exact nz ⟨z,zd,n⟩
  have flux(z):testFlux χ g z=0:=by
    by_cases zc:z∈tsupport χ
    · simp [testFlux,logDeriv_apply,zero z (ball_subset_closedBall (inside zc))]
    · simp [testFlux,fderiv_of_notMem_tsupport ℝ zc]
  have no(u): (orderAt g c R u:ℝ)*χ u=0:=by
    by_cases pos:χ u=0
    · rw [pos,mul_zero]
    have ub:=inside (subset_tsupport χ (show u∈support χ from pos))
    have ev:g =ᶠ[𝓝[≠] u] 0:=by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ub)] with v hv;exact zero v (ball_subset_closedBall hv)
    have top_:meromorphicOrderAt g u=⊤:=meromorphicOrderAt_eq_top_iff.mpr ev
    have eq:orderAt g c R u=0:=by change divisor g (closedBall c R) u=0;rw [divisor_apply an.meromorphicOn (ball_subset_closedBall ub),top_];rfl
    simp [eq]
  simp [show testFlux χ g=0 from funext flux,no]
variable {F G:PhysPlane→ℂ}{p:PhysPlane}{A:FullPointNormalization F p}
theorem TestCollar.pl (C:TestCollar A G){χ:PhysPlane→ℝ}(ss:support χ⊆C.O)(sc:ContDiff ℝ 2 χ)(nn:∀q,0≤χ q):
    (∀i,Integrable (testFlux (χ∘A.branch i) (G∘A.branch i))) ∧
    (∑i,∫z,testFlux (χ∘A.branch i) (G∘A.branch i) z)= -(2*Real.pi)*(fullTestedMass F G (fun q=>ENNReal.ofReal (χ q))).toReal:=by
  have b(i):=C.pull sc ss i
  have e(i):=pl_all (C.an i) ((b i).1.of_le (by decide)) (b i).2.1 (b i).2.2
  have r(i):0≤C.raw χ i:=Finset.sum_nonneg (fun t _=>mul_nonneg (by exact_mod_cast (show 0≤orderAt (G∘A.branch i) 0 (C.r i) t from (C.an i).divisor_nonneg t)) (nn _))
  refine ⟨fun i=>(e i).1,?_⟩
  rw [C.counts ss nn,ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _=>r i)),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>(e i).2)
end EAC.ResultI.Weighted15.Divisor16
end
