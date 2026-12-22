module
public import WeightedBadTestMass16
public import WeightedParametricTail16
@[expose] public section
noncomputable section
set_option maxHeartbeats 850000
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16
variable {n:ℕ}{V:Set (Point n)}
theorem moving_flux_tube (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))
    {u b:ℕ}(H:Rows b n)(L:ℕ)(ord:∀i j,(H*w.H) i j≠0→scaleWeights w j≤L):
    ∀Rmax>0,∃R ε:ℝ,0<R∧R≤Rmax∧0<ε∧∀(F G:MvPolynomial (Vars u 3 n b) ℂ),∃K:ℝ≥0∞,K≠⊤ ∧∀θ:Vec u,∀{t:ℂ},t≠0→‖t‖≤1→‖t‖≤R→
    ∀{D:Set Plane},IsOpen D→
    let f:=flatFamily (jointPhysical w) H F θ t;let g:=flatFamily (jointPhysical w) H G θ t;let W:=closedBall (planeCenter v) (4*R)
    W⊆D→AnalyticOnNhd ℂ f D→AnalyticOnNhd ℂ g D→(∀p∈D,f p=0→¬f=ᶠ[𝓝 p]0)→
    ∀B:PatchBank f (regularCurve f D),(∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)→∀{r δ:ℝ},(0<r)→(r≤R)→(8*r≤ε*‖t‖^L)→(0≤δ)→(δ≤r)→
    ∀{E:Set Plane},MeasurableSet E→E⊆closedBall (planeCenter v) R→
    (∀x∈E∩regularCurve f D,∃y,dist x y≤δ ∧ f y=0∧g y=0∧(∀ᶠz in 𝓝 y,f z=0→g z=0→z=y))→
    ∀(χ:Plane→ℝ),ContDiff ℝ 2 χ→∀k:ℝ,0≤k→(∀x∈E∩regularCurve f D,‖fderiv ℝ χ x‖≤k)→
    B.darg χ g E*(ENNReal.ofReal (r^2)*ballPay)≤K*ENNReal.ofReal k*ENNReal.ofReal δ*B.area W:=by
  intro Rmax maxPos
  obtain ⟨O,oh,oo,mc⟩:=family_physical_measures w v inside code
  obtain ⟨K₀,kf,O',oh',_,rec⟩:=family_deficit_net w v inside code
  obtain ⟨a,ap,U,un,_,mass⟩:=mc (u:=u) H L ord
  obtain ⟨e,ep,U',un',_,root⟩:=rec (u:=u) H L ord
  obtain ⟨R₀,r0,fit0⟩:=static_collar v (inter_mem oh oh') (inter_mem un un')
  let R:=min R₀ Rmax;have rp:0<R:=lt_min r0 maxPos
  have fit{t:ℂ}(h:‖t‖≤R)(z:Plane)(zm:z∈closedBall (planeCenter v) (9*R)):=fit0 (h.trans (min_le_left ..)) z (closedBall_subset_closedBall (by have h':R≤R₀:=min_le_left ..;linarith) zm)
  refine ⟨R,min a e,rp,min_le_right ..,lt_min ap ep,?_⟩;intro F G
  obtain ⟨cap,net⟩:=root F G
  obtain ⟨α,β,af,bf,run⟩:=mass F G
  let S:=‖clockTail‖
  refine ⟨β*ENNReal.ofReal S*cap*K₀,by finiteness,?_⟩
  intro θ t tn ts tr D op f g W inD an ag act B coords r δ rr rR rP dp dR E em inner near χ sc k kp bd
  let X:=regularCurve f D;let Y:={y:Plane|y∈closedBall (planeCenter v) (2*R)∧f y=0∧g y=0∧(∀ᶠz in 𝓝 y,f z=0→g z=0→z=y)}
  have fitY(q)(qm:q∈closedBall (planeCenter v) (4*R)):=fit tr q (closedBall_subset_closedBall (by linarith :4*R≤9*R) qm)
  have smallY:Y⊆closedBall (planeCenter v) (2*R):=fun _ z=>z.1
  obtain ⟨N,ne,nc⟩:=net θ tn ts D Y W op ((isCompact_closedBall ..).totallyBounded.subset smallY) an ag act B r rr (rP.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))) (by
    intro q qm;have sq:dist q (planeCenter v)≤2*R:=qm.1
    have within:closedBall q r⊆W:=by intro z zm;have zz:dist z q≤r:=zm;change dist z (planeCenter v)≤4*R;linarith [dist_triangle z q (planeCenter v)]
    have ff:=fitY q (closedBall_subset_closedBall (by linarith) qm.1)
    exact ⟨within.trans inD,within,ff.1.2,ff.2.2,qm.2⟩)
  have ex(x)(xm:x∈E∩X):∃q∈Y,dist x q≤δ:=by
    obtain ⟨q,distq,h⟩:=near x xm;have xb:dist x (planeCenter v)≤R:=inner xm.1
    exact ⟨q,⟨by rw [mem_closedBall];linarith [dist_triangle q x (planeCenter v),dist_comm x q],h⟩,distq⟩
  have xm:MeasurableSet X:=by change MeasurableSet (regularCurve f D);rw [←B.total];exact MeasurableSet.iUnion B.measurable
  have loc(q)(qm:q∈Y):B.darg χ g ((E∩X)∩closedBall q δ)≤β*ENNReal.ofReal (k*S)*ENNReal.ofReal δ:=by
    let T:=(E∩X)∩closedBall q δ
    have mT:MeasurableSet T:=(em.inter xm).inter measurableSet_closedBall
    have into(z)(zm:z∈X∩T):=fitY z (closedBall_subset_closedBall (by linarith) (inner zm.2.1.1))
    have fq:=fitY q (closedBall_subset_closedBall (by linarith) qm.1)
    have dpa:δ≤a*‖t‖^L:=calc _≤8*r:=by linarith
                            _≤_:=rP.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
    have go:=run θ tn ts (pairVec q) fq.2.1 B coords mT (fun z zm=>ag z zm.1.1) (fun z zm=>⟨(into z zm).1.1,(into z zm).2.1,(pairVec_dist ..).trans ((show dist z q≤δ from zm.2.2).trans dpa)⟩) q δ dp (fun _ m=>m.2.2)
    have d(z)(zm:z∈X∩T):‖fderiv ℝ (χ∘clockTail) (vecClock (t,z))‖≤k*S:=by
      rw [fderiv_comp _ (sc.differentiable (by decide) _) clockTail.differentiableAt,clockTail.fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_right (bd z zm.2.1) (norm_nonneg _))
    exact go.2 _ (sc.comp clockTail.contDiff) (k*S) (by dsimp [S];positivity) d
  have whole:=tube_payment (B.darg χ g) ne nc ex loc
  have su:B.darg χ g E=B.darg χ g (E∩X):=B.density_on _ em (em.inter xm) (by dsimp only [X];simp)
  rw [su];apply whole.trans_eq;rw [ENNReal.ofReal_mul kp];ring
end EAC.ResultI.Weighted15.Divisor16
end
