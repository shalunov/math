module
public import ECCountInteriorCloud16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}{J:Type}[Fintype J]{W:Set (Point n)}{f:J→Vec n→ℂ}

theorem chart_nonescape (c:SignedChart W (marks f) d)
    (M:ℕ→Space n→L[ℝ]Space d)(N:Space n→L[ℝ]Space d)(mt:Tendsto M atTop (𝓝 N))
    (T:Finset (Fin d)→Submodule ℝ (Space d))(cap:∀K,finrank ℝ (T K)≤K.card)
    (trap:∀K,planeTrap (fun i=>(M i).comp (faceMap c K)) (T K))(r:Space d):
    ∀ᵐβ:Space d,∀R:ChartRun c M r β,Landed W f N r β:=by
  classical
  let property(K:Finset (Fin d))(b:Fin n→Bool)(h:Fin d→Bool)(q:Row n)(β:Space d):Prop:=
    ∀R:ChartRun c M r β,(∀j,j∈K↔R.center j=0)→(∀j∈K,h j=false)→AnalyticAt ℂ (restLog c K b h q) R.center→
      (∀i,R.a i=baseRaw c b h (R.w i)+periodShift q)→Landed W f N r β
  have each(K b h q):∀ᵐβ:Space d,property K b h q β:=by
    rcases K.eq_empty_or_nonempty with eq|ne
    · subst K;filter_upwards [interior_angles c b h q M N mt r] with β good R flags _ an code
      exact good R (fun j eq=>Finset.notMem_empty j ((flags j).mpr eq)) an code
    · by_cases hf:∀j∈K,h j=false
      · obtain ⟨Q,nul,cover⟩:=closed_face_angles c K ne b h q hf M N mt (T K) (cap K) (trap K) r
        have av:∀ᵐβ:Space d,β∉Q:=compl_mem_ae_iff.mpr nul
        filter_upwards [av] with β good R flags _ an code
        exact (good (cover β R (fun j hj=>(flags j).mp hj) an code)).elim
      · exact Eventually.of_forall (fun _ _ _ hf' _ _=> (hf hf').elim)
  have joint:∀ᵐβ:Space d,∀K b h q,property K b h q β:=
    ae_all_iff.mpr (fun K=>ae_all_iff.mpr (fun b=>ae_all_iff.mpr (fun h=>ae_all_iff.mpr (each K b h))))
  filter_upwards [joint] with β ok R
  let K:=Finset.univ.filter (fun j=>R.center j=0)
  have flags(j):j∈K↔R.center j=0:=by simp [K]
  have inside:R.center∈ball 0 (2*c.rad):=closedBall_subset_ball (by linarith [c.positive]) R.core
  obtain ⟨b,h,raw,an⟩:=rest_analytic c K inside (fun j hj eq=>hj ((flags j).mpr eq))
  obtain ⟨R',same,q,code⟩:=R.fixed_code b h
  exact ok K b h q R' (fun j=>same ▸ flags j) raw (same ▸ an q) code

/-- One shared denominator subsequence works for every chart and every
coordinate face, before the positive-measure cloud or a sample is chosen. -/
theorem atlas_nonescape (C:Finset (SignedChart W (marks f) d))
    (M:ℕ→Space n→L[ℝ]Space d)(N:Space n→L[ℝ]Space d)(mt:Tendsto M atTop (𝓝 N)):
    ∃l:ℕ→ℕ,StrictMono l ∧∀r:Space d,∀ᵐβ:Space d,∀c∈C,∀R:ChartRun c (M∘l) r β,Landed W f N r β:=by
  classical
  let I:Type:={c//c∈C} × Finset (Fin d)
  let S(t:ℕ)(i:I):Submodule ℝ (Space d):=((M t).comp (faceMap i.1.val i.2)).toLinearMap.range
  have rk(t:ℕ)(i:I):finrank ℝ (S t i) ≤ i.2.card:=by
    simpa only [Module.finrank_pi,Fintype.card_fin] using
      (LinearMap.finrank_range_le (((M t).comp (faceMap i.1.val i.2)).toLinearMap))
  obtain ⟨l,lm,T,cap,trap⟩:=finite_plane_limits d S (fun i:I=>i.2.card) rk
  refine ⟨l,lm,fun r=>?_⟩
  have each(c:{c//c∈C}):∀ᵐβ:Space d,∀R:ChartRun c.val (M∘l) r β,Landed W f N r β:=
    chart_nonescape c.val (M∘l) N (mt.comp lm.tendsto_atTop) (fun K=>T (c,K)) (fun K=>cap _) (fun K=>trap (c,K)) r
  filter_upwards [ae_all_iff.mpr each] with β all c hc R;exact all ⟨c,hc⟩ R
end EAC.ResultI.Phase15
end

