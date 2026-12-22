module
public import ECCountAdjustableFluxTube16
public import ECCountOriginalSecondLimit16
public import WeightedSubexponentialFlux16
@[expose] public section
noncomputable section
set_option maxHeartbeats 850000
open Set Filter Topology Metric MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP StrictCone StrictCone.Freeze15 EACJensen16 EACJensen16.Raw16
variable {n h m:ℕ}{V:Set (Point n)}
theorem moving_test_loss (w:WeightedContact V)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(H:Rows h n)(N:Rows m n)
    (ord:RowBudget w (jointRows H N) w.b):
    ∃R₀>0,∀R:ℝ,0<R→R≤R₀→∀(f g:ℂ→Vec 2→ℂ),FlatWritten w H f→FlatWritten w (jointRows H N) g→
    ∀{U:Set Plane}(B:∀Y:ℝ,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U)),
    IsOpen U→closedBall (planeCenter v) (4*R)⊆U→
    (∀ᶠY:ℝ in atTop,AnalyticOnNhd ℂ (vectorRead f Y) U∧AnalyticOnNhd ℂ (vectorRead g Y) U∧
      (∀q∈U,vectorRead f Y q=0→¬vectorRead f Y=ᶠ[𝓝 q]0) ∧
      (∀i,∀x∈(B Y).P i,∃j:Bool,((B Y).C i).τ=coordL j))→
    (∃c:ℝ,0≤c∧∀ᶠY:ℝ in atTop,(B Y).area (closedBall (planeCenter v) (4*R))≤ENNReal.ofReal (c*Y^w.a))→
    ∀(E:ℝ→Set Plane)(χ:ℝ→Plane→ℝ), (∃j h':ℝ,0≤j∧∀ᶠY:ℝ in atTop,ContDiff ℝ 2 (χ Y)∧
       ∀q∈E Y∩regularCurve (vectorRead f Y) U,‖fderiv ℝ (χ Y) q‖≤j*exp (h'*Y^w.a))→
    (∃δ>0,∀ᶠY:ℝ in atTop,MeasurableSet (E Y)∧E Y⊆closedBall (planeCenter v) R∧
      ∀x∈E Y∩regularCurve (vectorRead f Y) U,∃y,dist x y≤exp (-(δ*Y^w.b))∧vectorRead f Y y=0∧vectorRead g Y y=0∧
        ∀ᶠz in 𝓝 y,vectorRead f Y z=0→vectorRead g Y z=0→z=y)→
    ∀u:ℝ,0<u→∀ᶠY:ℝ in atTop,(B Y).darg (χ Y) (vectorRead g Y) (E Y)≤ENNReal.ofReal (u*(Y^w.a*Y^w.b)):=by
  obtain ⟨R₀,ε,r0,ep,run⟩:=adjustable_flux_tube (u:=0) w v vi code (jointRows H N) w.b ord
  refine ⟨R₀,r0,?_⟩;intro R rp rr f g hf hg U B op sub hol tot E χ der iso
  obtain ⟨F,ef⟩:=hf;obtain ⟨G,eg⟩:=hg
  obtain ⟨K,kf,tube⟩:=run R rp rr (extendFamily m (noSlots F)) (noSlots G)
  have eF:∀t,flatFamily (jointPhysical w) (jointRows H N) (extendFamily m (noSlots F)) 0 t=fun z=>f t (pairVec z):=fun t=>(extend_family H N ..).trans ((noSlots_read ..).trans (funext (ef t)))
  have eG:∀t,flatFamily (jointPhysical w) (jointRows H N) (noSlots G) 0 t=fun z=>g t (pairVec z):=fun t=>(noSlots_read ..).trans (funext (eg t))
  obtain ⟨j,h',jp,jets⟩:=der;obtain ⟨δ,dp,near⟩:=iso;obtain ⟨c,cp,total⟩:=tot
  let A:=fun Y:ℝ=>Y^w.a;let D:=fun Y:ℝ=>Y^w.b;let η:=ε/8
  have ηp:0<η:=by dsimp [η];positivity
  obtain ⟨_,sep,xt,dt⟩:=previous_pitch_separation (X:=fun Y:ℝ=>Y) tendsto_id w.pos w.gap
  apply DepthCut.pay_moving_flux (h:=h') A D A (fun Y=>(B Y).darg (χ Y) (vectorRead g Y) (E Y)) (fun Y=>(B Y).area (closedBall (planeCenter v) (4*R))) ηp dp jp cp kf sep dt (xt.eventually_gt_atTop _) total
  have ratio:Tendsto (fun Y:ℝ=>exp (-(δ*D Y))/(η/D Y)) atTop (𝓝 0):=by
    simpa only [zero_mul,one_mul,zero_add] using (pitch_tail_price (j:=0) (k:=1) A D ηp (ξ:=1) zero_lt_one dp sep dt)
  have small:Tendsto (fun Y:ℝ=>η/D Y) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=η)).mul (tendsto_inv_atTop_zero.comp dt)
  have tlim:Tendsto (fun Y=>‖chartClock Y‖) atTop (𝓝 0):=by simpa using (tendsto_nhdsWithin_iff.mp chartClock_tendsto).1.norm
  filter_upwards [jets,near,hol,eventually_gt_atTop (1:ℝ),ratio.eventually (eventually_lt_nhds zero_lt_one),
    small.eventually (eventually_lt_nhds rp),tlim.eventually (eventually_lt_nhds rp)] with Y jet hit ana yp de rad tr
  have yy:=zero_lt_one.trans yp;have dy:0<D Y:=pow_pos yy _
  have tn:chartClock Y≠0:=norm_pos_iff.mp ((chartClock_spec yy).symm ▸ inv_pos.mpr yy)
  obtain ⟨em,ei,iso⟩:=hit
  have h:=tube (0:Vec 0) tn (by rw [chartClock_spec yy];exact inv_le_one_of_one_le₀ yp.le) tr.le op
  dsimp only at h
  rw [eF,eG] at h
  have lim:8*(η/D Y)≤ε*‖chartClock Y‖^w.b:=by rw [chartClock_spec yy,inv_pow];dsimp [η,D];ring_nf;exact le_rfl
  have hh:=h sub ana.1 ana.2.1 ana.2.2.1 (B Y) ana.2.2.2 (div_pos ηp dy) rad.le lim (exp_pos _).le
    ((div_lt_one (div_pos ηp dy)).mp de).le em ei iso (χ Y) jet.1 _ (mul_nonneg jp (exp_pos _).le) jet.2
  change (B Y).darg (χ Y) (fun z=>g (chartClock Y) (pairVec z)) (E Y) * _ ≤ _
  simp only [neg_mul,A] at hh ⊢
  convert hh using 2 <;> first | rfl | simp [η,D,A,vectorRead]
end EAC.ResultI.Weighted15.Divisor16
end
