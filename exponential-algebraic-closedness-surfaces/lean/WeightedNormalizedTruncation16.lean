module
public import WeightedDiscTest16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real MeromorphicOn MeromorphicAt
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem truncation_all_branches:
  ∃K:ℝ,1≤K ∧ ∀{g:ℂ→ℂ}{c:ℂ}{R:ℝ}{χ:ℂ→ℝ},
    AnalyticOnNhd ℂ g (closedBall c R)→ContDiff ℝ 2 χ→HasCompactSupport χ→tsupport χ⊆ball c R→∀a:ℝ,
    |(2*π)*(∑u∈bank g c R,(orderAt g c R u:ℝ)*χ u)-(∫z,testLap χ z*cutPotential a g z)| ≤
      K*(∫z in {w|w∈tsupport χ ∧ ‖g w‖≤exp (a+1)},|testFlux χ g z|):=by
  obtain ⟨K,kp,test⟩:=truncation_error
  refine ⟨K,kp,?_⟩
  intro g c R χ an sc ss inside a
  by_cases nz:∃w∈closedBall c R,g w≠0
  · obtain ⟨w,wd,wn⟩:=nz;exact test an (disc_nonident an (convex_closedBall c R).isPreconnected wd wn) sc ss inside a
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
  have test:=tested_cut a sc ss (an.mono (inside.trans ball_subset_closedBall))
  simp [no,test.2.2,flux]
variable {F:Plane→ℂ}{b c:ℂ}
def chartRadius (u:ℝ)(m:ℕ):ℝ:=exp (u/m)
def branchDiv (A:DiscAtlas F b c)(χ:Plane→ℝ)(G:Plane→ℂ)(j:ℝ)(i:Fin A.size):ℝ:=
  ∑u∈bank (G ∘ A.φ i) 0 (chartRadius j (A.e i)),(orderAt (G ∘ A.φ i) 0 (chartRadius j (A.e i)) u:ℝ)*cappedTest A χ i u
/-- Actual tested truncation for ANY union of normalized branches, including
branches on which the tested function is identically zero. Constant is universal. -/
theorem normalized_truncation:
    ∃K:ℝ,1≤K ∧ ∀(A:DiscAtlas F b c)(χ:Plane→ℝ)(G:Plane→ℂ)(s:Finset (Fin A.size))(j j':ℝ),
    j<j'→j'<A.h→ContDiff ℝ 2 χ→(∀p,χ p≠0→‖p.1-b‖≤exp j)→
    (∀i,AnalyticOnNhd ℂ (G ∘ A.φ i) (rootDisc A.h (A.e i)))→∀a:ℝ,
    |(2*π)*(∑i∈s,branchDiv A χ G j' i)-
      ∑i∈s,∫z,testLap (cappedTest A χ i) z*cutPotential a (G ∘ A.φ i) z| ≤
      K*∑i∈s,∫z in {w|w∈tsupport (cappedTest A χ i) ∧ ‖G (A.φ i w)‖≤exp (a+1)},|testFlux (cappedTest A χ i) (G ∘ A.φ i) z|:=by
  obtain ⟨K,kp,est⟩:=truncation_all_branches
  refine ⟨K,kp,?_⟩
  intro A χ G s j j' jl jh sc support aa a
  have test(i:Fin A.size):=capped_test A sc (jl.trans jh) support i
  have ins(i:Fin A.size):tsupport (cappedTest A χ i)⊆ball 0 (chartRadius j' (A.e i)):=
    (capped_support A support i).trans (innerCap_sub jl (A.epos i))
  have bound(i:Fin A.size):=est ((aa i).mono (innerCap_sub jh (A.epos i))) (test i).1 (test i).2.1 (ins i) a
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.mul_sum];exact Finset.sum_le_sum fun i _=>bound i
end EAC.ResultI.Weighted15.Divisor16
end
