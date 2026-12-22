module
public import StrictOrdinaryFreeze16
public import StrictResidualCoordinates16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Phase15 Freeze15
variable {n d:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
theorem countable_real_near {J:Type} [Countable J] (v:WeightCone d) (f:J→WeightCone d→ℂ)
    {r:ℝ} (rp:0<r) (an:∀j,AnalyticOnNhd ℝ (f j) (ball v r))
    (nz:∀j,¬(f j=ᶠ[𝓝 v]fun _=>0)):
    ∀ᶠ b₀ in 𝓝 v,∃ᶠ b in 𝓝 b₀,∀j,f j b≠0:=by
  let B:=ball v r
  have op:IsOpen B:=isOpen_ball
  let _ :BaireSpace B:=op.baireSpace
  let U (j:J):Set B:={b|f j b.val≠0}
  have uo (j:J):IsOpen (U j):=isOpen_ne_fun (continuousOn_iff_continuous_domRestrict.mp (an j).continuousOn) continuous_const
  have ud (j:J):Dense (U j):=by
    apply dense_iff_inter_open.mpr
    intro T ht ht'
    obtain ⟨b,hb⟩:=ht'
    by_contra! empty
    have vanish:∀ᶠ y in 𝓝 b.val,f j y=0:=by
      filter_upwards [(op.isOpenMap_subtype_val _ ht).mem_nhds ⟨b,hb,rfl⟩] with y hy
      obtain ⟨z,hz,rfl⟩:=hy
      by_contra hn
      exact (Set.notMem_empty z) (empty ▸ (show z∈T ∩ U j from ⟨hz,hn⟩))
    apply nz j
    filter_upwards [ball_mem_nhds v rp] with z hz
    exact (an j).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected b.property vanish hz
  have de:Dense {z:B|∀j,f j z.val≠0}:=(dense_iInter_of_isOpen uo ud).mono (fun z hz j=>mem_iInter.mp hz j)
  filter_upwards [ball_mem_nhds v rp] with w hw
  let v0:B:=⟨w,hw⟩
  rw [←op.nhdsWithin_eq v0.property]
  exact (frequently_nhds_subtype_iff B v0 _).mp (mem_closure_iff_frequently.mp (de v0))

theorem analytic_imagCenter (w:WeightCone d):AnalyticAt ℝ (imagCenter (d:=d)) w:=by
  apply analyticAt_pi_iff.mpr;intro i
  change AnalyticAt ℝ (fun v:WeightCone d=>Complex.I*(v i:ℂ)) w
  exact analyticAt_const.fun_mul (Complex.ofRealCLM.analyticAt _ |>.comp ((ContinuousLinearMap.proj (R:=ℝ) i).analyticAt w))

def OrdinaryLift.leading (L:OrdinaryLift V W X) (w:WeightCone 2):WeightCone n:=realVector (L.S (center w))
def OrdinaryLift.identical (L:OrdinaryLift V W X) (q:Row n):Prop:=
  ∀ᶠw in 𝓝 L.v,wt q (L.leading w)=0

theorem OrdinaryLift.analytic_leading (L:OrdinaryLift V W X):
    ∃r:ℝ,0<r ∧ ∀q:Row n,AnalyticOnNhd ℝ (fun w=>(wt q (L.leading w):ℂ)) (ball L.v r):=by
  have cent (w:WeightCone 2):AnalyticAt ℝ (center (d:=2)) w:=
    ((boundaryInclusion 2).restrictScalars ℝ |>.analyticAt _).comp (analytic_imagCenter w)
  have near:=centers_cont.continuousAt.tendsto (x:=L.v) |>.eventually L.hol.eventually_analyticAt
  obtain ⟨r,rp,inc⟩:=Metric.mem_nhds_iff.mp near
  refine ⟨r,rp,fun q w hw=>?_⟩
  let T:= (inc hw).restrictScalars (𝕜:=ℝ)
  have e:AnalyticAt ℝ (fun u=>L.S (center u)) w:=T.comp (cent w)
  have re:AnalyticAt ℝ L.leading w:=analyticAt_pi_iff.mpr fun i=>
    (Complex.reCLM.analyticAt _).comp (analyticAt_pi_iff.mp e i)
  let A:=((LinearMap.proj (R:=ℝ) (0:Fin 1)).comp (realRows (fun _:Fin 1=>q))).toContinuousLinearMap
  have a (u:WeightCone n):A u=wt q u:=realRows_coord (fun _:Fin 1=>q) u 0
  have ra:=A.analyticAt _ |>.comp re
  have h:AnalyticAt ℝ (fun u=>wt q (L.leading u)) w:=by simpa only [Function.comp_def,a] using ra
  exact (Complex.ofRealCLM.analyticAt _).comp h
end EAC.ResultI.StrictCone.OrdLift16
end
