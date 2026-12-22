module
public import WeightedAbsVariation15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15

theorem weak_approx_complete (f:ℕ→ℂ) (g:ℕ→ℕ→ℂ) (L:ℕ→ℂ) (E:ℕ→ℝ) (el:Tendsto E atTop (𝓝 0))
    (gl:∀q,Tendsto (g q) atTop (𝓝 (L q))) (bd:∀q,∀ᶠ m in atTop,dist (f m) (g q m)≤E q):
    ∃P:ℂ,Tendsto f atTop (𝓝 P) ∧ ∀q,dist P (L q)≤E q:=by
  have cq:CauchySeq f:=by
    apply Metric.cauchySeq_iff.mpr;intro ε ep
    obtain ⟨q,small⟩:=(el.eventually (gt_mem_nhds (show 0<ε/4 by positivity))).exists
    obtain ⟨N,hn⟩:=eventually_atTop.mp (bd q)
    obtain ⟨M,hm⟩:=Metric.cauchySeq_iff.mp (gl q).cauchySeq (ε/4) (by positivity)
    refine ⟨max M N,fun m mb k kb=>?_⟩
    have a:=hn m ((le_max_right ..).trans mb);have b:=hn k ((le_max_right ..).trans kb)
    have c:=hm m ((le_max_left ..).trans mb) k ((le_max_left ..).trans kb)
    linarith [dist_triangle (f m) (g q m) (f k),dist_triangle (g q m) (g q k) (f k),dist_comm (f k) (g q k)]
  obtain ⟨P,pl⟩:=cauchySeq_tendsto_of_complete cq
  exact ⟨P,pl,fun q=>le_of_tendsto (pl.dist (gl q)) (bd q)⟩

theorem weak_approx_uniq {P Q:ℂ} (L:ℕ→ℂ) (E:ℕ→ℝ) (el:Tendsto E atTop (𝓝 0))
    (p:∀q,dist P (L q)≤E q) (q:∀j,dist Q (L j)≤E j):P=Q:=by
  have lim:Tendsto (fun j=>E j+E j) atTop (𝓝 0):=by simpa using el.add el
  have b:dist P Q≤0:=ge_of_tendsto' lim (fun j=>by
    have a:=p j;have b:=q j;linarith [dist_triangle P (L j) Q,dist_comm Q (L j)])
  exact dist_le_zero.mp b
end EAC.ResultI.Weighted15
end
