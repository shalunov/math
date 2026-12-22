module
public import WeightedDepthAreaLower16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open BoundaryNet
theorem thin_finite (T:Finset Plane){r:ℝ}(rp:0<r):∃E:Finset Plane,E⊆T ∧
    (E:Set Plane).Pairwise (fun x y=>2*r<dist x y) ∧ ∀x∈T,∃y∈E,dist x y≤2*r:=by
  induction T using Finset.induction_on with
  | empty=>exact ⟨∅,by simp,by simp,by simp⟩
  | @insert p T no ih=>
    obtain ⟨E,es,sp,cov⟩:=ih
    by_cases near:∃y∈E,dist p y≤2*r
    · exact ⟨E,es.trans (Finset.subset_insert _ _),sp,fun x m=>by rcases Finset.mem_insert.mp m with rfl|old;exact near;exact cov x old⟩
    · refine ⟨insert p E,Finset.insert_subset_insert _ es,?_,?_⟩
      · rw [Finset.coe_insert];apply sp.insert;intro b bm _
        have far:2*r<dist p b:=lt_of_not_ge (fun low=>near ⟨b,bm,low⟩)
        exact ⟨far,dist_comm p b ▸ far⟩
      · intro x m;rcases Finset.mem_insert.mp m with rfl|old
        · exact ⟨x,Finset.mem_insert_self ..,by simp;linarith⟩
        · obtain ⟨b,bm,low⟩:=cov x old;exact ⟨b,Finset.mem_insert_of_mem bm,low⟩
theorem sparse_centers {Y:Set Plane}(tb:TotallyBounded Y){r:ℝ}(rp:0<r):
    ∃E:Finset Plane,(E:Set Plane)⊆Y ∧(E:Set Plane).Pairwise (fun x y=>2*r<dist x y) ∧∀x∈Y,∃y∈E,dist x y≤3*r:=by
  obtain ⟨T,sub,fi,cov⟩:=Metric.finite_approx_of_totallyBounded tb r rp
  obtain ⟨E,es,sp,cv⟩:=thin_finite fi.toFinset rp
  refine ⟨E,(show (E:Set Plane)⊆T from (fun x m=>fi.mem_toFinset.mp (es m))).trans sub,sp,?_⟩
  intro x xm;obtain ⟨q,hq⟩:=mem_iUnion.mp (cov xm);obtain ⟨m,low⟩:=mem_iUnion.mp hq
  obtain ⟨b,bm,bc⟩:=cv q (fi.mem_toFinset.mpr m);refine ⟨b,bm,?_⟩
  have l:dist x q<r:=low;linarith [dist_triangle x q b]
theorem count_area {S W:Set Plane}(μ:Measure Plane)(lm:MeasurableSet S)(E:Finset Plane){r:ℝ}
    (sp:(E:Set Plane).Pairwise (fun x y=>2*r<dist x y)){c K:ℝ≥0∞}
    (pay:∀p∈E,c≤K*μ (closedBall p r∩S))(inc:∀p∈E,closedBall p r∩S⊆W):
    E.card*c≤K*μ W:=by
  let V(p:Plane):Set Plane:=closedBall p r∩S
  have sj:(E:Set Plane).PairwiseDisjoint V:=by
    intro p pm q qm ne
    exact (closedBall_disjoint_closedBall (by simpa [two_mul] using sp pm qm ne)).mono inter_subset_left inter_subset_left
  calc
    _=∑p∈E,c:=by simp
    _≤∑p∈E,K*μ (V p):=Finset.sum_le_sum pay
    _=K*μ (⋃p∈E,V p):=by rw [←Finset.mul_sum,measure_biUnion_finset sj (fun _ _=>measurableSet_closedBall.inter lm)]
    _≤_:=mul_le_mul_right (measure_mono (iUnion₂_subset inc)) _
theorem depth_interior_net:
    ∃K:ℝ≥0∞,K≠⊤∧∀{F G:Plane→ℂ}{U S W:Set Plane},IsOpen U→AnalyticOnNhd ℂ F U→AnalyticOnNhd ℂ G U→
    (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→∀B:PatchBank F (regularCurve F U),∀r h:ℝ,0<r→TotallyBounded S→
    (∀p∈S,closedBall p r⊆U∧F p=0∧‖G p‖≤h∧closedBall p r⊆W)→
    ∃E:Finset Plane,(E:Set Plane)⊆S ∧
       (E.card:ℝ≥0∞)*(ENNReal.ofReal (r^2)*(ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1)))≤K*B.area (W∩depthRegion U G h) ∧
       ∀x∈S,(∃y∈E,dist x y≤3*r) ∨ ∃z∈depthBoundary F G h,dist x z≤r:=by
  obtain ⟨K,fin,est⟩:=depth_area_lower;refine ⟨K,fin,?_⟩
  intro F G U S W op an ag active B r h rp tb ins
  let T:=S∩{p|Disjoint (closedBall p r) (depthBoundary F G h)}
  obtain ⟨E,es,sep,cov⟩:=sparse_centers (tb.subset (inter_subset_left (s:=S) (t:={p|Disjoint (closedBall p r) (depthBoundary F G h)}))) rp
  refine ⟨E,es.trans inter_subset_left,?_,?_⟩
  · apply count_area B.area (depthRegion_meas op ag.continuousOn h) E sep
    · intro p pm;have hp:=ins p (es pm).1
      exact est op an ag active B rp hp.1 hp.2.1 hp.2.2.1 (es pm).2
    · intro p pm;exact Set.inter_subset_inter_left _ (ins p (es pm).1).2.2.2
  · intro x xm;by_cases d:Disjoint (closedBall x r) (depthBoundary F G h)
    · left;exact cov x ⟨xm,d⟩
    · right;obtain ⟨z,m,b⟩:=Set.not_disjoint_iff.mp d
      exact ⟨z,b,by simpa [dist_comm] using m⟩
end EAC.ResultI.Weighted15.Divisor16
end
