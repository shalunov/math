module
public import WeightedPhysicalIsolation16
public import WeightedTruncationError16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:Plane→ℂ}{b c:ℂ}
def cappedTest (A:DiscAtlas F b c)(χ:Plane→ℝ)(i:Fin A.size):ℂ→ℝ:=
  (rootDisc A.h (A.e i)).indicator (χ ∘ A.φ i)
def innerCap (j:ℝ)(e:ℕ):Set ℂ:=closedBall 0 (Real.exp (j/(e:ℝ)))
theorem innerCap_sub {j h:ℝ}{m:ℕ}(jh:j<h)(mp:0<m):innerCap j m ⊆ rootDisc h m:=
  closedBall_subset_ball (Real.exp_lt_exp.mpr ((div_lt_div_iff_of_pos_right (by exact_mod_cast mp : (0:ℝ)<m)).mpr jh))
theorem innerCap_iff {j:ℝ}{m:ℕ}(mp:0<m)(z:ℂ):z∈innerCap j m ↔ ‖z^m‖≤Real.exp j:=by
  rw [innerCap,mem_closedBall,dist_zero_right,norm_pow,←inner_power j mp]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le mp.ne').symm
theorem capped_support (A:DiscAtlas F b c){χ:Plane→ℝ}{j:ℝ}
    (supp:∀p,χ p≠0→‖p.1-b‖≤Real.exp j)(i:Fin A.size):
    tsupport (cappedTest A χ i)⊆innerCap j (A.e i):=by
  apply closure_minimal _ isClosed_closedBall
  intro t ht
  have inc:t∈rootDisc A.h (A.e i):=by by_contra out;exact ht (indicator_of_notMem out _)
  have nz:χ (A.φ i t)≠0:=by simpa only [cappedTest,mem_support,indicator_of_mem inc,comp_apply] using ht
  apply (innerCap_iff (A.epos i) t).mpr
  simpa [DiscAtlas.φ,parametrization] using supp _ nz
theorem capped_test (A:DiscAtlas F b c){χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ){j:ℝ}(jh:j<A.h)
    (supp:∀p,χ p≠0→‖p.1-b‖≤Real.exp j)(i:Fin A.size):
    ContDiff ℝ 2 (cappedTest A χ i) ∧ HasCompactSupport (cappedTest A χ i) ∧
      ∀t∈rootDisc A.h (A.e i),cappedTest A χ i =ᶠ[𝓝 t] χ ∘ A.φ i:=by
  let D:=rootDisc A.h (A.e i)
  have same(t)(ht:t∈D):cappedTest A χ i =ᶠ[𝓝 t] χ ∘ A.φ i:=
    by filter_upwards [(isOpen_ball.mem_nhds ht : D∈𝓝 t)] with z hz;exact indicator_of_mem hz _
  have support:=capped_support A supp i
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure support,same⟩
  intro t
  by_cases td:t∈D
  · have an:ContDiffAt ℝ 2 (A.φ i) t:=((A.analytic_φ i t td).contDiffAt (n:=2)).restrict_scalars ℝ
    exact (sc.contDiffAt.comp t an).congr_of_eventuallyEq (same t td)
  · have nt:t∉tsupport (cappedTest A χ i):=fun m=>td (innerCap_sub jh (A.epos i) (support m))
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp nt)
/-- An analytic readout on the genuine plane zero set is either identically zero
on a normalized disc, or has finite true divisor orders everywhere there. -/
theorem disc_nonident {g:ℂ→ℂ}{D:Set ℂ}(an:AnalyticOnNhd ℂ g D)(conn:IsPreconnected D)
    {z:ℂ}(zd:z∈D)(non:g z≠0):∀w∈D,meromorphicOrderAt g w≠⊤:=
  fun w wd=>an.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected conn zd wd (by simp [(an _ zd).meromorphicOrderAt_eq,(an _ zd).analyticOrderAt_eq_zero.mpr non])
end EAC.ResultI.Weighted15.Divisor16
end
