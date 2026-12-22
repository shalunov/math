module
public import StrictTraceAbsolute16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
variable {d n m:ℕ}
/-- Absolute (not merely signed) cutoff error on the entire parameter patch.
Consequently, arbitrary measurable pieces of overlapping charts can be used
without any chartwise partition of unity or cancellation between charts. -/
theorem absolute_mark_error (P:Matrix (Fin (d+1)) (Fin n) ℂ) (C:Rows n (d+1))
    (u:Fin n→Vec (d+1)→ℂ) (au:∀i,AnalyticAt ℂ (u i) 0) (nu:∀i,u i 0≠0)
    (zero:∀ᶠ z in 𝓝 (0:Vec (d+1)),∀j,z j=0→(∀k,k≠j→z k≠0)→normedVolume P C u z=0)
    (D:Rows m (d+1)) (a:Fin m→Vec (d+1)→ℂ) (aa:∀i,AnalyticAt ℂ (a i) 0) (na:∀i,a i 0≠0):
    ∃U∈𝓝 (0:Vec (d+1)),IsOpen U ∧ ∀S⊆U,MeasurableSet S→
      (∀ᶠ e:ℝ in 𝓝[>] 0,IntegrableOn (testedFlux (markCut e D a) P (chartMonomial C u)) S) ∧
      Tendsto (fun e:ℝ=>∫t in S,‖testedFlux (markCut e D a) P (chartMonomial C u) t‖) (𝓝[>] 0) (𝓝 0):=by
  classical
  choose U hu op est using coordinate_error_vanishes P C u au nu zero D a aa na
  refine ⟨⋂j,U j,Filter.iInter_mem.mpr hu,isOpen_iInter_of_finite op,?_⟩
  intro S sub ms
  let f (e:ℝ) (j:Fin (d+1)) (x:Vec (d+1)):=dZ (markCut e D a) x (axis j)*cofactorFlux P (chartMonomial C u) axis j x
  let q (j:Fin (d+1)):=(-1:ℂ)^j.val
  have h (e x):testedFlux (markCut e D a) P (chartMonomial C u) x=∑j,q j*f e j x:=by
    unfold testedFlux;apply Finset.sum_congr rfl;intro j _;unfold f q;ring
  have b (j:Fin (d+1)):=est j S (sub.trans (iInter_subset _ j)) ms
  have ae:∀ᶠ e:ℝ in 𝓝[>] 0,∀j,IntegrableOn (f e j) S:=eventually_all.mpr fun j=>(b j).1
  have i:∀ᶠ e:ℝ in 𝓝[>] 0,IntegrableOn (testedFlux (markCut e D a) P (chartMonomial C u)) S:=by
    filter_upwards [ae] with e he;simp_rw [funext (h e)]
    apply integrable_finsetSum;intro j _;exact (he j).const_mul _
  refine ⟨i,?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _=>integral_nonneg fun _=>norm_nonneg _)
  · filter_upwards [i,ae] with e it all
    calc
      _ ≤ ∫x in S,∑j,‖f e j x‖:=by
        apply integral_mono it.norm (integrable_finsetSum _ fun j _=>(all j).norm)
        intro x;dsimp only;rw [h];apply (norm_sum_le ..).trans
        simp [q]
      _ = ∑j,∫x in S,‖f e j x‖:=integral_finsetSum _ (fun j _=>(all j).norm)
  · simpa [f] using tendsto_finsetSum Finset.univ (fun j _=>(b j).2)
end EAC.ResultI.StrictCone.Trace16
end
