module
public import StrictUniformSlots16
public import StrictOldMarkNeighborhood16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Algebra Polynomial Real
open scoped Classical
namespace EACJensen16.OldGrowth
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15 EAC.ResultI.Weighted15.Leaf16
variable {n k:ℕ}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem uniform_moderate (w:WeightedContact V)(U:ℝ)(up:0<U)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(P:Presentation n k):
    Moderate (capFilter w U) (scale w.a) (fun p=>ambientRead A P p.1 (reading w p)):=by
  have basic:=cap_basic w U
  have big:=basic.mono (fun _ h=>h.2.2.1)
  induction P using Polynomial.induction_on' with
  | add f g h j=>
    simpa only [ambientRead,eval₂_add] using plus _ _ big h j
  | monomial m c=>
    have st:=poly _ _ big (fun p=>signals (EAC.graph (reading w p))∘labels A) (uniform_slot w U up A ord) c
    have ph:Moderate (capFilter w U) (scale w.a) (fun p=>p.1^m):=by
      refine ⟨0,le_rfl,basic.mono fun p h=>?_⟩
      simpa only [zero_mul,exp_zero,norm_pow] using pow_le_one₀ (norm_nonneg p.1) h.2.1 (n:=m)
    simpa only [ambientRead,eval₂_monomial] using times _ _ big st ph
/-- The physical neighborhood is chosen before any prior/residual polynomial,
its degree, coefficient list, or required depth. Each finite polynomial only
changes the constant in the slow exponential estimate. -/
theorem uniform_mark_radius (w:WeightedContact V)(v:Vec 2)(vo:v∈w.O)(A:Rows k n)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃r>0,∀P:Presentation n k,∃C≥0,∀t∈Metric.ball (0:ℂ) r,t≠0→∀z∈Metric.ball v r,
      let g:=fixedMark w A P t;let E:=exp (C*scale w.a (t,z))
      AnalyticAt ℂ g z ∧‖g z‖≤E ∧‖fderiv ℂ g z‖≤E/r ∧‖fderiv ℂ (fderiv ℂ g) z‖≤2*E/r^2:=by
  let U:=‖w.s (0,v)‖+1
  have up:0<U:=by dsimp [U];positivity
  have bound:∀ᶠp:ℂ×Vec 2 in 𝓝 (0,v),‖w.s p‖<U:=(w.hol v vo).continuousAt.norm.eventually_lt_const (by dsimp [U];linarith)
  obtain ⟨δ,dp,hit⟩:=Metric.eventually_nhds_iff_ball.mp (bound.and (w.hol v vo).eventually_analyticAt)
  let r:=min δ 1/4
  have rp:0<r:=by dsimp [r];positivity
  have four:4*r≤δ:=by dsimp [r];linarith [min_le_left δ 1]
  have r1:r≤1:=by dsimp [r];linarith [min_le_right δ 1]
  refine ⟨r,rp,?_⟩;intro P
  obtain ⟨C,cp,cost⟩:=uniform_moderate w U up A ord P
  refine ⟨C,cp,?_⟩;intro t ht nt z hz g E
  have near(y:Vec 2)(hy:y∈Metric.ball v (4*r)) : ‖w.s (t,y)‖<U ∧ AnalyticAt ℂ w.s (t,y):=by
    apply hit;rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨(Metric.mem_ball.mp ht).trans_le (by linarith),(Metric.mem_ball.mp hy).trans_le four⟩
  have tn:‖t‖≤1:=(show ‖t‖<r by simpa only [Metric.mem_ball,dist_zero_right] using ht).le.trans r1
  have an:AnalyticOnNhd ℂ g (Metric.ball v (4*r)):=fun y hy=>mark_analytic w nt (near y hy).2 A P
  have bd:∀y∈Metric.ball v (4*r),‖g y‖≤E:=fun y hy=>(Filter.eventually_principal.mp cost) (t,y) (show (t,y)∈{p:ℂ×Vec 2|p.1≠0 ∧‖p.1‖≤1 ∧‖w.s p‖<U} from ⟨nt,tn,(near y hy).1⟩)
  have sub:z∈Metric.ball v (4*r):=Metric.ball_subset_ball (by linarith) hz
  exact ⟨an z sub,bd z sub,bounded_two_derivatives rp an bd z hz⟩
end EACJensen16.OldGrowth
end
