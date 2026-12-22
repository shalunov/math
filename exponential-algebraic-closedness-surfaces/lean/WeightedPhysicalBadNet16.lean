module
public import WeightedDepthPacking16
public import ECCountDepthPhysicalCode16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open BoundaryNet Phase15
theorem encoded_dist {p:Plane}{v:CR 2}{r:ℝ}(h:∀i,|planeHome p i-v i|≤r):
    dist p (planeHome.symm v)≤2*r:=by
  have val:∀i:Fin 2,‖pairVec p i-decode v i‖≤2*r:=by
    intro i;have re:=h (Fin.castAdd 2 i);have im:=h (Fin.natAdd 2 i)
    change |(encode (pairVec p)) _-_|≤r at re im
    simp only [encode,Fin.append_left,Fin.append_right] at re im
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp [decode,Complex.sub_re,Complex.sub_im] at *;linarith
  rw [Prod.dist_eq,max_le_iff,dist_eq_norm,dist_eq_norm];exact ⟨val 0,val 1⟩
theorem anchor_centers {I:Type*}[Fintype I]{S:Set Plane}(z:I→Plane){r:ℝ}:
    ∃E:Finset Plane,(E:Set Plane)⊆S ∧ E.card≤Fintype.card I ∧∀x∈S,(∃i,dist x (z i)≤r)→∃y∈E,dist x y≤2*r:=by
  let J:=Finset.univ.filter fun i:I=>∃x∈S,dist x (z i)≤r
  have has(i:J):∃x∈S,dist x (z i.val)≤r:=(Finset.mem_filter.mp i.property).2
  choose ctr mem near using has
  let E:Finset Plane:=Finset.univ.image ctr
  refine ⟨E,?_,?_,?_⟩
  · intro x hx;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx;exact mem i
  · calc E.card≤Finset.univ.card:=Finset.card_image_le
         _=J.card:=by simp
         _≤Fintype.card I:=Finset.card_le_univ J
  · intro x xm; rintro ⟨i,xi⟩
    let j:J:=⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,xm,xi⟩⟩
    refine ⟨ctr j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
    have hz:dist (z i) (ctr j)≤r:=(dist_comm (ctr j) (z i)) ▸ near j
    linarith [dist_triangle x (z i) (ctr j)]
theorem depth_net_with_boundary:
    ∃K:ℝ≥0∞,K≠⊤∧∀{F G:Plane→ℂ}{U S W:Set Plane},IsOpen U→AnalyticOnNhd ℂ F U→AnalyticOnNhd ℂ G U→
    (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→∀B:PatchBank F (regularCurve F U),∀r h:ℝ,0<r→TotallyBounded S→
    (∀p∈S,closedBall p r⊆U∧F p=0∧‖G p‖≤h∧closedBall p r⊆W)→
    ∀{I:Type}[Fintype I] (c:I→CR 2),(∀x∈S,∀z∈depthBoundary F G h,dist x z≤r→∃i,∀j,|planeHome z j-c i j|≤r)→
    ∃E J:Finset Plane,(E:Set Plane)⊆S ∧(J:Set Plane)⊆S ∧J.card≤Fintype.card I ∧
       (E.card:ℝ≥0∞)*(ENNReal.ofReal (r^2)*(ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1)))≤K*B.area (W∩depthRegion U G h) ∧
       ∀x∈S,∃y∈E∪J,dist x y≤6*r:=by
  obtain ⟨K,fin,est⟩:=depth_interior_net
  refine ⟨K,fin,?_⟩;intro F G U S W op an ag active B r h rp tb ins I _ c bd
  obtain ⟨E,es,ec,cover⟩:=est op an ag active B r h rp tb ins
  obtain ⟨J,js,jc,jcov⟩:=anchor_centers (S:=S) (r:=3*r) (fun i=>planeHome.symm (c i))
  refine ⟨E,J,es,js,jc,ec,?_⟩;intro x xm
  rcases cover x xm with ⟨y,ym,d⟩|⟨z,zm,d⟩
  · exact ⟨y,Finset.mem_union_left _ ym,by linarith⟩
  · obtain ⟨i,v⟩:=bd x xm z zm d
    have dz:=encoded_dist v
    obtain ⟨y,ym,dy⟩:=jcov x xm ⟨i,by linarith [dist_triangle x z (planeHome.symm (c i))]⟩
    exact ⟨y,Finset.mem_union_right _ ym,by linarith⟩
end EAC.ResultI.Weighted15.Divisor16
end
