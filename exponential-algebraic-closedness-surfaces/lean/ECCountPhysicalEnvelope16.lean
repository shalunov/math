module
public import ECCountPhysicalDeficitFee16
public import ECCountOriginalMaxUpper16
@[expose] public section
noncomputable section
set_option maxHeartbeats 750000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 Block16 Leaf16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem source_collar (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O):
    ∃s>0,∀ᶠY:ℝ in atTop,chartClock Y≠0 ∧∀x∈ball (planeCenter v) s,AnalyticAt ℂ w.s (chartClock Y,pairVec x):=by
  obtain ⟨s,sp,hol⟩:=eventually_nhds_iff_ball.mp (w.hol _ vi).eventually_analyticAt
  refine ⟨s,sp,?_⟩
  have time:∀ᶠY in atTop,chartClock Y∈ball 0 s:=(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1.eventually (ball_mem_nhds _ sp)
  filter_upwards [time,chartClock_tendsto.eventually self_mem_nhdsWithin] with Y ht nt
  refine ⟨nt,?_⟩;intro x hx
  apply hol;rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨ht,(pairVec_center v ▸ pairVec_dist x (planeCenter v)).trans_lt hx⟩
theorem source_holomorphic (w:WeightedContact V)(y:ℝ)(z:Plane)(tn:chartClock y≠0)(an:AnalyticAt ℂ w.s (chartClock y,pairVec z)):
    (∀(A:Rows k n)(p:Presentation n k),AnalyticAt ℂ (vectorRead (fixedMark w A p) y) z) ∧
    (∀(C:Rows b n)(S:Finset (Row b))(hs:S.Nonempty),ContinuousAt (sourceHeight w C S hs y) z) ∧
    (∀(A:Rows k n)(C:Rows b n)(Q:LaurentOver (baseRing q A) b),AnalyticAt ℂ (vectorRead (fun t u=>physicalCut A C Q (graph (restored w t u))) y) z) ∧
    (∀(A:Rows k n)(C:Rows b n)(B:DifferentialLeaf (OldRing q A))(P:LaurentRing (Clock.T B.L) b)(D:ResidualPresentation A B P),
      AnalyticAt ℂ (vectorRead (fun t u=>D.atPoint C t (restored w t u)) y) z):=by
  refine ⟨fun A p=>(mark_analytic w tn an A p).comp (pairVec_analytic z),?_,fun A C Q=>(printed_vec_hol w A C Q tn an).comp (pairVec_analytic z),
    fun A C B P D=>(D.holomorphic w C tn an).comp (pairVec_analytic z)⟩
  intro C S hs
  have rd:AnalyticAt ℂ (fun u=>restored w (chartClock y) (pairVec u)) z:=(read_analytic w tn an).comp (pairVec_analytic z)
  have vec:AnalyticAt ℂ (fun u=>addMap C (restored w (chartClock y) (pairVec u))) z:=
    analyticAt_pi_iff.mpr (fun i=>lin_analytic _ (fun j=>(analyticAt_pi_iff.mp rd) j))
  exact ((newtonMax_cont S hs).continuousAt.comp vec.continuousAt).div_const _
theorem source_height_bound (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (C:Rows b n)(order:RowBudget w C w.b):
    ∃s>0,∀(S:Finset (Row b))(hn:S.Nonempty),∃B≥0,∀ᶠY:ℝ in atTop,
    ∀x∈ball (planeCenter v) s,|sourceHeight w C S hn Y x|≤B:=by
  obtain ⟨c,cp,near⟩:=size_of_rows w C w.b order _ vi
  obtain ⟨s,sp,run⟩:=eventually_nhds_iff_ball.mp near
  refine ⟨s,sp,?_⟩;intro S hn
  let M:ℝ:=∑a∈S,∑i,|(a i:ℝ)|
  have mp:0≤M:=by dsimp [M];positivity
  refine ⟨M*c,mul_nonneg mp cp.le,?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1.eventually (ball_mem_nhds _ sp),eventually_gt_atTop (1:ℝ)] with Y ht yl
  have yp:0<Y:=zero_lt_one.trans yl
  have nt:chartClock Y≠0:=by apply norm_pos_iff.mp;rw [chartClock_spec yp];positivity
  intro x hx
  have near:(chartClock Y,pairVec x)∈ball ((0:ℂ),imagCenter v) s:=by
    rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨ht,(pairVec_center v ▸ pairVec_dist x (planeCenter v)).trans_lt hx⟩
  have bound:=run _ near nt (by rw [chartClock_spec yp];exact inv_le_one_of_one_le₀ yl.le)
  simp only [chartClock_spec yp,inv_pow,inv_inv] at bound
  let z:=addMap C (restored w (chartClock Y) (pairVec x))
  obtain ⟨a,as,eq⟩:=Finset.exists_mem_eq_sup' hn (fun a:Row b=>(lin a z).re)
  change |newtonMax S hn z/Y^w.b|≤_
  rw [abs_div,abs_of_pos (pow_pos yp _),div_le_iff₀ (pow_pos yp _),newtonMax,eq]
  have mass:(∑i,|(a i:ℝ)|)≤M:=Finset.single_le_sum (f:=fun a:Row b=>∑i,|(a i:ℝ)|) (fun i _=>by positivity) as
  calc |(lin a z).re|≤(∑i,|(a i:ℝ)|)*(c*Y^w.b):=lin_abs_width _ _ bound
       _≤M*(c*Y^w.b):=by gcongr
       _=_:=by ring
end EAC.ResultI.Weighted15.Divisor16
end
