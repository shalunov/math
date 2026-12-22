module
public import ECCountEscapeRank16
public import ECCountFlagTube16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Matrix Module
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {p a d:ℕ}

/-- One face of a monomial chart. The same approximating linear map is
applied to the diverging real logarithms and to the bounded arguments.
Only the real drift can belong to a larger limiting plane than the true
image. This is the strict loss which rules out that face at fixed modulus. -/
theorem face_escape_signature (L:Space a→L[ℝ]Space d)(M:ℕ→Space a→L[ℝ]Space d)
    (mc:Tendsto M atTop (𝓝 L))(T:Submodule ℝ (Space d))
    (closed:∀(v:ℕ→Space d)(w:Space d),(∀i,v i∈(M i).toLinearMap.range)→Tendsto v atTop (𝓝 w)→w∈T)
    (x y:ℕ→Space a)(xr:Tendsto (fun i=>‖x i‖) atTop atTop)(bounded:∃K,∀ᶠ i in atTop,‖y i‖≤K)
    (u v:Space d)(real:Tendsto (fun i=>M i (x i)) atTop (𝓝 u))(imag:Tendsto (fun i=>M i (y i)) atTop (𝓝 v)):
    finrank ℝ L.toLinearMap.range<a ∧L.toLinearMap.range≤T ∧u∈T ∧v∈L.toLinearMap.range:=by
  have ct:Continuous (fun z:(Space a→L[ℝ]Space d) × Space a=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  refine ⟨moving_rank_drops mc xr real,?_,closed _ _ (fun i=>⟨x i,rfl⟩) real,?_⟩
  · rintro w ⟨z,rfl⟩;apply closed (fun i=>M i z) _ (fun i=>⟨z,rfl⟩)
    exact ct.continuousAt.tendsto.comp (mc.prodMk_nhds tendsto_const_nhds)
  obtain ⟨K,bd⟩:=bounded
  have incl:∀ᶠ i in atTop,y i∈closedBall 0 K:=bd.mono (fun i h=>by simpa using h)
  obtain ⟨w,_,φ,mono,lim⟩:=(isCompact_closedBall (0:Space a) K).isSeqCompact.subseq_of_frequently_in incl.frequently
  refine ⟨w,tendsto_nhds_unique (ct.continuousAt.tendsto.comp ((mc.comp mono.tendsto_atTop).prodMk_nhds lim)) (imag.comp mono.tendsto_atTop)⟩

theorem face_regular_or_null (H:Vec p→Vec d)(L:Space a→L[ℝ]Space d)(T:Submodule ℝ (Space d))
    (room:p+a≤d)(cap:finrank ℝ T≤a)(r:Space d):
    ∃Q:Set (Space d),volume Q=0 ∧∀(b:Space d)(z:Vec p),AnalyticAt ℂ H z→
      ∀(M:ℕ→Space a→L[ℝ]Space d),Tendsto M atTop (𝓝 L)→
      (∀(v:ℕ→Space d)(w:Space d),(∀i,v i∈(M i).toLinearMap.range)→Tendsto v atTop (𝓝 w)→w∈T)→
      ∀(x y:ℕ→Space a),Tendsto (fun i=>‖x i‖) atTop atTop→ (∃K,∀ᶠi in atTop,‖y i‖≤K)→
      Tendsto (fun i=>M i (x i)) atTop (𝓝 (r-realVector (H z)))→
      Tendsto (fun i=>M i (y i)) atTop (𝓝 (b-imagVec (H z)))→b∈Q:=by
  classical
  by_cases yes:L.toLinearMap.range≤T ∧ finrank ℝ L.toLinearMap.range<a
  · let S:=L.toLinearMap.range
    refine ⟨{b:Space d|∃z,AnalyticAt ℂ H z ∧ r-realVector (H z)∈T ∧ b-imagVec (H z)∈S},
      unequal_drift_null H S T yes.1 (by omega) (by dsimp [S];omega) r,?_⟩
    intro b z an M mt enclosure x y esc bd real imag
    have h:=face_escape_signature L M mt T enclosure x y esc bd _ _ real imag
    exact ⟨z,an,h.2.2.1,h.2.2.2⟩
  · refine ⟨∅,measure_empty,?_⟩
    intro b z _ M mt enclosure x y esc bd real imag
    have h:=face_escape_signature L M mt T enclosure x y esc bd _ _ real imag
    exact (yes ⟨h.2.1,h.1⟩).elim
end EAC.ResultI.Phase15
end

