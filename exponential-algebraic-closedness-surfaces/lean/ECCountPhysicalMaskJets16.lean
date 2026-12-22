module
public import ECCountMovingFluxLoss16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Metric MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Block16 StrictCone StrictCone.Freeze15 EACJensen16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {n k:ℕ}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem properDepth_mul {A:Rows k n}{p m:Presentation n k}(hp:properDepth (q:=q) A p)(hm:properDepth (q:=q) A m):properDepth (q:=q) A (p*m):=by
  unfold properDepth;rw [Polynomial.map_mul];exact mul_ne_zero hp hm
theorem mark_product (w:WeightedContact V)(A:Rows k n)(p m:Presentation n k)(Y:ℝ)(x:Plane):
    vectorRead (fixedMark w A (p*m)) Y x=vectorRead (fixedMark w A p) Y x*vectorRead (fixedMark w A m) Y x:=Polynomial.eval₂_mul _ _
theorem plane_marks (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(ord:RowBudget w A w.a):
    ∃r>0,∀p:Presentation n k,∃h:ℝ,0≤h∧∀ᶠY:ℝ in atTop,∀x∈ball (planeCenter v) r,
    AnalyticAt ℂ (vectorRead (fixedMark w A p) Y) x ∧ ‖vectorRead (fixedMark w A p) Y x‖≤exp (h*Y^w.a):=by
  obtain ⟨r,rp,run⟩:=uniform_mark_radius w (imagCenter v) vi A ord
  refine ⟨r,rp,?_⟩;intro p;obtain ⟨h,hp,rd⟩:=run p
  refine ⟨h,hp,?_⟩
  filter_upwards [(tendsto_nhdsWithin_iff.mp chartClock_tendsto).1.eventually (ball_mem_nhds (0:ℂ) rp),eventually_gt_atTop (0:ℝ)] with Y tim yp
  have tn:chartClock Y≠0:=norm_pos_iff.mp ((chartClock_spec yp).symm ▸ inv_pos.mpr yp)
  intro x xm
  have b:=rd (chartClock Y) tim tn (pairVec x) (by change dist _ _<r;rw [←pairVec_center v];exact (pairVec_dist ..).trans_lt xm)
  exact ⟨b.1.comp (pairVec_analytic x),by simpa [vectorRead,EACJensen16.OldGrowth.scale,chartClock_spec yp] using b.2.1⟩
theorem outside_product (w:WeightedContact V)(A:Rows k n)(p m:Presentation n k){Y h d:ℝ}{x:Plane}
    (ub:‖vectorRead (fixedMark w A p) Y x‖≤exp (h*Y^w.a))
    (good:exp (-(d*Y^w.a))<‖vectorRead (fixedMark w A (p*m)) Y x‖):
    exp (-((d+h)*Y^w.a))<‖vectorRead (fixedMark w A m) Y x‖:=by
  rw [mark_product,norm_mul] at good
  apply lt_of_not_ge;intro no;apply good.not_ge
  exact (mul_le_mul ub no (norm_nonneg _) (exp_pos _).le).trans_eq (by rw [←exp_add];congr 1;ring)
theorem below_product (w:WeightedContact V)(A:Rows k n)(p m:Presentation n k){Y h d:ℝ}{x:Plane}
    (ub:‖vectorRead (fixedMark w A m) Y x‖≤exp (h*Y^w.a))
    (bad:‖vectorRead (fixedMark w A p) Y x‖≤exp (-((d+h)*Y^w.a))):
    ‖vectorRead (fixedMark w A (p*m)) Y x‖≤exp (-(d*Y^w.a)):=by
  rw [mark_product,norm_mul]
  exact (mul_le_mul bad ub (norm_nonneg _) (exp_pos _).le).trans_eq (by rw [←exp_add];congr 1;ring)
theorem moving_jet_cost {w:WeightedContact V}{v:Fin 2→ℝ}{A:Rows k n}{p:Presentation n k}{χ:Plane→ℝ}
    (sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ){r R h:ℝ}(rp:0<r)(sp:R<r)(hp:0≤h)
    (up:∀ᶠY:ℝ in atTop,∀x∈ball (planeCenter v) r, AnalyticAt ℂ (vectorRead (fixedMark w A p) Y) x ∧
       ‖vectorRead (fixedMark w A p) Y x‖≤exp (h*Y^w.a)) (γ:ℝ)(gp:0<γ):
    ∃j H:ℝ,0≤j∧∀ᶠY:ℝ in atTop,∀x∈closedBall (planeCenter v) R,
      exp (-(5/γ*Y^w.a))≤‖vectorRead (fixedMark w A p) Y x‖→
      ‖fderiv ℝ (DepthCut.badCut χ (γ/Y^w.a) (vectorRead (fixedMark w A p) Y)) x‖≤j*exp (H*Y^w.a):=by
  let d:=r-R;have dp:0<d:=sub_pos.mpr sp
  obtain ⟨k,kp,bd⟩:=DepthCut.true_jet_ceiling sc hc
  have kn:0≤k:=zero_le_one.trans kp
  refine ⟨k+k*(2*γ)*(2/d),5/γ+h,by positivity,?_⟩
  filter_upwards [up,eventually_gt_atTop (1:ℝ)] with Y growth y1
  let A':=Y^w.a;have ap:1≤A':=one_le_pow₀ y1.le;have ap':0<A':=zero_lt_one.trans_le ap
  intro x xm lo
  have inc:ball x d⊆ball (planeCenter v) r:=by
    intro z zm;change dist z (planeCenter v)<r;have z0:dist z x<d:=zm;have x0:dist x (planeCenter v)≤R:=xm;dsimp [d] at z0;linarith [dist_triangle z x (planeCenter v)]
  have cpos:0<γ/A':=div_pos gp ap'
  refine (bd dp cpos (fun y ym=>(growth _ (inc ym)).1) (fun y ym=>(growth _ (inc ym)).2) lo).trans ?_
  change k+k*(2*(γ/A'))*(exp (5/γ*A')*(2*exp (h*A')/d))≤_
  have ee:exp (5/γ*A')*exp (h*A')=exp ((5/γ+h)*A'):=by rw [←exp_add,add_mul]
  have ge:1≤exp ((5/γ+h)*A'):=Real.one_le_exp (by positivity)
  have gg:γ/A'≤γ:=div_le_self gp.le ap
  calc _≤k+k*(2*γ)*(exp (5/γ*A')*(2*exp (h*A')/d)):=by gcongr
       _=k+(k*(2*γ)*(2/d))*exp ((5/γ+h)*A'):=by rw [←ee];ring
       _≤(k+k*(2*γ)*(2/d))*exp ((5/γ+h)*A'):=by rw [add_mul k];apply add_le_add_left;simpa using mul_le_mul_of_nonneg_left ge kn
end EAC.ResultI.Weighted15.Divisor16
end
