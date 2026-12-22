module
public import WeightedParametricTail16
public import WeightedParameterBalls16
public import WeightedParameterNets16
@[expose] public section
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16
variable {n:ℕ}{V:Set (Point n)}
/-- All smaller collared test balls, with a single a priori upper radius. -/
theorem local_parametric_tail (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))
    {u b m:ℕ}(H:Rows b n)(N:Rows m n)(a d:ℕ)(oldOrder:∀i j,(H*w.H) i j≠0→scaleWeights w j≤a)
    (newOrder:∀i j,(jointRows H N*w.H) i j≠0→scaleWeights w j≤d):
    ∃R₀ ε η:ℝ,0<R₀∧0<ε∧0<η∧∀R:ℝ,0<R→R≤R₀→∀(F P:MvPolynomial (Vars u 3 n b) ℂ)(G:MvPolynomial (Vars u 3 n (b+m)) ℂ),
    ∀{χ:Plane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→∃A J K:ℝ≥0∞,A≠⊤∧J≠⊤∧K≠⊤∧
    ∀θ:Vec u,∀{t:ℂ},t≠0→‖t‖≤1→‖t‖≤R→∀{D:Set Plane},IsOpen D→
    let f:=flatFamily (jointPhysical w) H F θ t;let p:=flatFamily (jointPhysical w) H P θ t
    let g:=flatFamily (jointPhysical w) (Fin.append H N) G θ t
    let W:=closedBall (planeCenter v) (4*R)
    W⊆D→AnalyticOnNhd ℂ f D→AnalyticOnNhd ℂ p D→AnalyticOnNhd ℂ g D→(∀q∈D,f q=0→¬f=ᶠ[𝓝 q]0)→
    ∀(B:PatchBank f (regularCurve f D)),(∀i,∀z∈B.P i,∃j:Bool,(B.C i).τ=coordL j)→
    ∀{r ρ δ h:ℝ},(0<r) → (r≤ρ) → (8*ρ≤R) → (8*ρ≤ε*‖t‖^a) → (8*r≤η*‖t‖^d) → (0≤δ) → (δ≤r) → (0≤h) →
    ∀{E:Set Plane},MeasurableSet E→E⊆closedBall (planeCenter v) R→
    (∀x∈E∩regularCurve f D,h<‖p x‖→∃y,dist x y≤δ ∧ f y=0∧g y=0∧(∀ᶠz in 𝓝 y,f z=0→g z=0→z=y))→
    B.tailMeasure χ g r E*ballPay≤A*B.area (W∩depthRegion D p h)+J*ENNReal.ofReal (r/ρ)*B.area W+
      K*ENNReal.ofReal (δ/r)*B.area W:=by
  obtain ⟨C,C',cf,ck,O,oh,_,dc⟩:=family_depth_cost w v inside code
  obtain ⟨ε,ep,U,uh,_,bc⟩:=dc (u:=u) H a oldOrder
  obtain ⟨K₀,kf,O',oh',_,nc⟩:=family_deficit_net w v inside code
  obtain ⟨η,yp,U',uh',_,zc⟩:=nc (u:=u) (Fin.append H N) d newOrder
  obtain ⟨R₁,e₁,lp,zp,localB⟩:=family_pitch_balls (u:=u) w v inside code (Fin.append H N) d newOrder
  obtain ⟨R₂,lq,guard⟩:=static_collar v (inter_mem oh oh') (inter_mem uh uh')
  let R₀:=min R₁ R₂
  let e:=min η e₁
  have r₀pos:0<R₀:=lt_min lp lq
  refine ⟨R₀,ε,e,r₀pos,ep,lt_min yp zp,?_⟩
  intro R rpos rb F P G χ sc hc
  obtain ⟨J,jf,old⟩:=bc F P
  obtain ⟨cap,root⟩:=zc (extendFamily m F) G
  obtain ⟨α,β,af,bf,balls⟩:=localB (extendFamily m F) G sc hc
  let M:=α*36+β*6
  refine ⟨M*C',M*C*J,(α+β)*cap*K₀,by unfold M;finiteness,by unfold M;finiteness,by finiteness,?_⟩
  intro θ t tn ts tr D op f p g W inD an ap ag act B coords r ρ δ h rp small oldRad oldPitch newPitch dp smallD hp E em inner lower
  let X:=regularCurve f D
  let Bad:=E∩X∩{x|‖p x‖≤h}
  let T:=E∩X∩{x|h<‖p x‖}
  let Y: Set Plane:={y|y∈closedBall (planeCenter v) (2*R) ∧ f y=0∧g y=0∧(∀ᶠz in 𝓝 y,f z=0→g z=0→z=y)}
  have R1:R≤R₁:=rb.trans (min_le_left ..);have R2:R≤R₂:=rb.trans (min_le_right ..)
  have fit(x:Plane)(xm:x∈closedBall (planeCenter v) (9*R)):=guard (tr.trans R2) x (closedBall_subset_closedBall (by linarith : 9*R≤9*R₂) xm)
  have smallY:Y⊆closedBall (planeCenter v) (2*R):=fun _ m=>m.1
  have smallB:Bad⊆closedBall (planeCenter v) R:=fun _ m=>inner m.1.1
  have loc(p':Plane)(pm:p'∈closedBall (planeCenter v) (2*R))(s:ℝ)(sp:0≤s)(sr:s≤6*r):
      B.area (closedBall p' s)≤α*(ENNReal.ofReal s)^2 ∧ B.darg χ g (closedBall p' s)≤β*ENNReal.ofReal s:=by
    have rP:6*r≤e₁*‖t‖^d:=calc _≤8*r:=by linarith
                               _≤_:=newPitch
                               _≤_:=mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
    have q:=@balls θ t tn ts (tr.trans R1) (regularCurve f D)
    dsimp only at q
    rw [extend_family] at q
    exact q B coords (fun x m=>ag x m.1) p' (closedBall_subset_closedBall (by linarith) pm) s sp (by linarith) (sr.trans rP)
  have oldFit(x)(xm:x∈Bad): f x=0∧‖p x‖≤h∧closedBall x ρ⊆D∧closedBall x ρ⊆W ∧
      ∀z∈closedBall x (8*ρ),vecClock (t,z)∈O∧(t,pairVec z)∈U:=by
    have xb:dist x (planeCenter v)≤R:=smallB xm
    have within:closedBall x ρ⊆W:=by intro z zm;change dist z (planeCenter v)≤4*R;have h':dist z x≤ρ:=zm;linarith [dist_triangle z x (planeCenter v)]
    refine ⟨xm.1.2.2.1,xm.2,within.trans inD,within,?_⟩
    intro z zm;have xz:dist z x≤8*ρ:=zm
    have h':=fit z (by rw [mem_closedBall];linarith [dist_triangle z x (planeCenter v)])
    exact ⟨h'.1.1,h'.2.1⟩
  let μ:=B.tailMeasure χ g r
  have oldCost:=old θ tn ts D Bad W op ((isCompact_closedBall ..).totallyBounded.subset smallB) an ap act B r ρ h rp small oldPitch hp oldFit μ (M*ENNReal.ofReal r) (by
    intro x xm
    have c:=loc x (closedBall_subset_closedBall (by linarith) (smallB xm)) (6*r) (by positivity) le_rfl
    change μ (Bad∩closedBall x (6*r))≤_
    apply (measure_mono (inter_subset_right (s:=Bad))).trans
    rw [show μ=B.tailMeasure χ g r from rfl,B.tail_apply]
    calc _≤α*(ENNReal.ofReal (6*r))^2+ENNReal.ofReal r*(β*ENNReal.ofReal (6*r)):=add_le_add c.1 (mul_le_mul_right c.2 _)
         _=_:=by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),ENNReal.ofReal_ofNat];unfold M;ring)
  have zz:=root θ tn ts D Y W op ((isCompact_closedBall ..).totallyBounded.subset smallY)
  dsimp only at zz
  rw [extend_family] at zz
  obtain ⟨N₀,ne,cnt⟩:=zz an ag act B r rp (newPitch.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))) (by
    intro y ym;have yr:dist y (planeCenter v)≤2*R:=ym.1
    have within:closedBall y r⊆W:=by intro z zm;change dist z (planeCenter v)≤4*R;have h':dist z y≤r:=zm;linarith [dist_triangle z y (planeCenter v)]
    have fg:=fit y (closedBall_subset_closedBall (by linarith) ym.1)
    exact ⟨within.trans inD,within,fg.1.2,fg.2.2,ym.2⟩)
  have cc:=coupled_tail_bound (g:=g) B χ em (T:=T) (Bad:=Bad) (fun x xm=>by
    by_cases hn:‖p x‖≤h
    · exact Or.inl ⟨xm,hn⟩
    · exact Or.inr ⟨xm,lt_of_not_ge hn⟩) rp dp smallD ne (C:=M*(C'*B.area (W∩depthRegion D p h)+(C*B.area W)*ENNReal.ofReal (r/ρ)*J)) (by
      apply oldCost.trans_eq;ring) cnt (by
    intro x xm;obtain ⟨y,dxy,fy,gy,isolated⟩:=lower x xm.1 xm.2
    have c:dist x (planeCenter v)≤R:=inner xm.1.1
    exact ⟨y,⟨by rw [mem_closedBall];linarith [dist_triangle y x (planeCenter v),dist_comm x y],fy,gy,isolated⟩,dxy⟩)
    (α:=α) (β:=β) (by intro y ym;have b:=loc y ym.1 δ dp (by linarith);exact ⟨(measure_mono inter_subset_right).trans b.1,(measure_mono inter_subset_right).trans b.2⟩)
  apply cc.trans_eq;ring
end EAC.ResultI.Weighted15.Divisor16
end
