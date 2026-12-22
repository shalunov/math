module
public import ECCountBranchLevelNull16
public import WeightedBranchIsolation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.BoundaryNet
open Divisor16
variable {F G:ℂ × ℂ → ℂ}{b c:ℂ}
def depthBoundary (F G:ℂ × ℂ→ℂ)(h:ℝ):Set (ℂ × ℂ):=
  {x|F x=0 ∧ ‖G x‖=h ∧ ∃ᶠy in 𝓝 x,F y=0 ∧ h<‖G y‖}
theorem nonflat_on_disc (A:DiscAtlas F b c)(i:Fin A.size){t:ℂ}{h:ℝ}
    (ht:t∈rootDisc A.h (A.e i) \ {0})(inside:(A.φ i t).2∈ball c A.R)
    (front:A.φ i t∈depthBoundary F G h):
    ¬(G∘A.φ i)=ᶠ[𝓝 t] fun _=>G (A.φ i t):=by
  intro e
  obtain ⟨N,inc,op,nt⟩:=_root_.mem_nhds_iff.mp e
  have ev:=A.local_inverse i ht op nt
  have nh:∀ᶠq in 𝓝 (A.φ i t),q.2∈ball c A.R:=(isOpen_ball.preimage continuous_snd).mem_nhds inside
  obtain ⟨q,⟨qz,more⟩,qi,ret⟩:=(front.2.2.and_eventually (nh.and ev)).exists
  obtain ⟨u,un,hit⟩:=ret (ball_subset_closedBall qi) qz
  have val:G q=G (A.φ i t):=hit ▸ inc un
  rw [val,front.2.1] at more;exact lt_irrefl _ more

theorem local_atlas_null (A:DiscAtlas F b c){S:Set (ℂ × ℂ)}{p:ℂ × ℂ→ℂ}{h:ℝ}
    (zeros:∀x∈S,x∈depthBoundary F G h)
    (an:∀x∈S,AnalyticAt ℂ G x)(dp:∀x∈S,DifferentiableAt ℝ p x)
    (sing:∀ᶠz in 𝓝 c,F (b,z)=0→z=c):
    ∃U∈𝓝 (b,c),volume (p '' (U∩S))=0:=by
  classical
  let U:Set (ℂ × ℂ):={x|x.1∈ball b (Real.exp A.h) ∧ x.2∈ball c A.R ∧ (F (b,x.2)=0→x.2=c)}
  have un:U∈𝓝 (b,c):=(((continuous_fst.continuousAt (x:=(b,c))).eventually (ball_mem_nhds b (Real.exp_pos _))).and
    (((continuous_snd.continuousAt (x:=(b,c))).eventually (ball_mem_nhds c A.Rpos)).and ((continuous_snd.continuousAt (x:=(b,c))).eventually (p:=fun z=>F (b,z)=0→z=c) sing)))
  let T(i:Fin A.size):Set ℂ:=(rootDisc A.h (A.e i) \ {0}) ∩ A.φ i ⁻¹' (U∩S)
  have null(i):volume (T i)=0:=by
    apply nonflat_level_null (f:=G∘A.φ i) (c:=h)
    · intro t ht;exact (an _ ht.2.2).comp ((A.analytic_φ i) _ ht.1.1)
    · intro t ht;exact nonflat_on_disc A i ht.1 ht.2.1.2.1 (zeros _ ht.2.2)
    · intro t ht;exact (zeros _ ht.2.2).2.1
  have imageNull(i):volume ((p∘A.φ i) '' T i)=0:=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z hz=>((dp _ hz.2.2).comp z (((A.analytic_φ i) _ hz.1.1).differentiableAt.restrictScalars ℝ)).differentiableWithinAt) (null i)
  refine ⟨U,un,measure_mono_null ?_ (measure_union_null (measure_singleton (p (b,c))) (measure_iUnion_null imageNull))⟩
  rintro _ ⟨x,hx,rfl⟩
  have van: F x=0:=(zeros x hx.2).1
  by_cases xb:x.1=b
  · left;apply congrArg p
    apply Prod.ext xb;exact hx.1.2.2 (by simpa only [←xb] using van)
  · right
    obtain ⟨i,t,ht,hit⟩:=A.total x.1 ⟨hx.1.1,xb⟩ x.2 (ball_subset_closedBall hx.1.2.1) van
    change A.φ i t=x at hit
    exact mem_iUnion.mpr ⟨i,t,⟨ht,show A.φ i t∈U∩S by rw [hit];exact hx⟩,congrArg p hit⟩
end EAC.ResultI.Weighted15.BoundaryNet
end
