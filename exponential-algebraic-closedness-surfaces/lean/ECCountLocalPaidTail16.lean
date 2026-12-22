module
public import ECCountLocalGeometry16
public import ECCountStagePitch16
public import ECCountPlaneRoot16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1500000
open Set Filter Topology Metric MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16
variable {n:ℕ}{V:Set (Point n)}
theorem local_paid_tail (w:WeightedContact V)(v:Fin 2→ℝ)(inside:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)){u b m:ℕ}(H:Rows b n)(N:Rows m n)(a d:ℕ)
    (oldOrder:∀i j,(H*w.H) i j≠0→scaleWeights w j≤a)(newOrder:∀i j,(jointRows H N*w.H) i j≠0→scaleWeights w j≤d):
    ∃R₀>0,∀R:ℝ,0<R→R≤R₀→∀(F P:MvPolynomial (Vars u 3 n b) ℂ)(G:MvPolynomial (Vars u 3 n (b+m)) ℂ),
    ∀{χ:Plane→ℝ},ContDiff ℝ 2 χ→HasCompactSupport χ→
    ∀{ι Θ:Type}{l:Filter ι}(t:ι→ℂ)(slot:ι→Vec u)(A D M:ι→ℝ)(U E:ι→Set Plane)(h:Θ→ι→ℝ),
    let f:=fun z=>flatFamily (jointPhysical w) H F (slot z) (t z)
    let p:=fun z=>flatFamily (jointPhysical w) H P (slot z) (t z)
    let g:=fun z=>flatFamily (jointPhysical w) (Fin.append H N) G (slot z) (t z)
    let W:=closedBall (planeCenter v) (4*R)
    ∀B:(z:ι)→PatchBank (f z) (regularCurve (f z) (U z)),
    Tendsto t l (𝓝[≠] 0)→Tendsto A l atTop→Tendsto D l atTop→Tendsto (fun z=>A z/D z) l (𝓝 0)→
    (∀ᶠz in l,0<M z ∧ (‖t z‖^a)⁻¹≤A z ∧ (‖t z‖^d)⁻¹≤D z)→
    (∀ᶠz in l,IsOpen (U z) ∧W⊆U z ∧AnalyticOnNhd ℂ (f z) (U z) ∧ AnalyticOnNhd ℂ (p z) (U z) ∧
      AnalyticOnNhd ℂ (g z) (U z) ∧ (∀q∈U z,f z q=0→¬f z=ᶠ[𝓝 q]0) ∧
      (∀i,∀x∈(B z).P i,∃j:Bool,((B z).C i).τ=coordL j) ∧ MeasurableSet (E z) ∧ E z⊆closedBall (planeCenter v) R)→
    (∃C:ℝ,0≤C∧∀ᶠz in l,(B z).area W≤ENNReal.ofReal (C*M z))→
    (∀u:ℝ,0<u→∃θ:Θ,∀ᶠz in l,(B z).area (W∩depthRegion (U z) (p z) (h θ z))≤ENNReal.ofReal (u*M z))→
    (∃c>0,∀θ:Θ,∀ᶠz in l,0≤h θ z ∧∀x∈E z∩regularCurve (f z) (U z),h θ z<‖p z x‖→
      ∃y,dist x y≤exp (-(c*D z)) ∧f z y=0 ∧g z y=0∧(∀ᶠu in 𝓝 y,f z u=0→g z u=0→u=y))→
    ∀u:ℝ,0<u→∀ᶠz in l,(B z).area (E z)≤ENNReal.ofReal (u*M z) ∧
      (B z).darg χ (g z) (E z)≤ENNReal.ofReal (u*(M z*D z)):=by
  obtain ⟨R₀,ε,η,r₀p,ep,ηp,frame⟩:=local_parametric_tail (u:=u) w v inside code H N a d oldOrder newOrder
  refine ⟨R₀,r₀p,?_⟩;intro R rp rb F P G χ sc hc ι Θ l t slot A D M U E h f p g W B tz atop dtop sep rate geo total old near
  obtain ⟨α,J,K,af,jf,kf,pay⟩:=frame R rp rb F P G sc hc
  obtain ⟨c,cp,hit⟩:=near
  let ξ:=ε/8;let η₀:=η/8
  have ξp:0<ξ:=by unfold ξ;positivity
  have η₀p:0<η₀:=by unfold η₀;positivity
  apply two_scale_tail A D M (fun z=>(B z).area (E z)) (fun z=>(B z).darg χ (g z) (E z)) _ _ η₀p ξp cp (rate.mono fun _ z=>z.1) sep dtop af jf kf total old
  · intro θ
    have logs:=pitch_tail_price A D (j:=0) (k:=1) η₀p ξp cp sep dtop
    have tube:Tendsto (fun z=>exp (-(c*D z))/(η₀/D z)) l (𝓝 0):=by simpa only [zero_mul,one_mul,zero_add] using logs
    have oldNew:Tendsto (fun z=>(η₀/ξ)*(A z/D z)) l (𝓝 0):=by simpa only [mul_zero] using (tendsto_const_nhds (x:=η₀/ξ)).mul sep
    have tn:∀ᶠz in l,t z≠0:=tz.eventually self_mem_nhdsWithin
    have top':Tendsto (fun z=>‖t z‖) l (𝓝 0):=by simpa using (tendsto_nhdsWithin_iff.mp tz).1.norm
    filter_upwards [rate,geo,hit θ,tn,top'.eventually (eventually_lt_nhds (lt_min rp zero_lt_one)),
      atop.eventually_gt_atTop (max 1 (8*ξ/R)),dtop.eventually_gt_atTop 0,
      tube.eventually (eventually_lt_nhds zero_lt_one),oldNew.eventually (eventually_lt_nhds zero_lt_one)] with z time geom meet nt norm oldLarge newLarge tiny step
    obtain ⟨op,sub,an,ap,ag,active,coord,em,inner⟩:=geom
    obtain ⟨hp,land⟩:=meet
    have nn:=_root_.norm_pos_iff.mpr nt
    have oa:0<A z:=lt_trans zero_lt_one ((le_max_left ..).trans_lt oldLarge)
    have rsmall:η₀/D z≤ξ/A z:=by apply (div_le_div_iff₀ newLarge oa).mpr;apply le_of_lt;field_simp at step;linarith
    have oldrad:8*(ξ/A z)≤R:=by have lm:8*ξ/R<A z:=(le_max_right ..).trans_lt oldLarge;field_simp at lm ⊢;linarith
    have oldcap:8*(ξ/A z)≤ε*‖t z‖^a:=by
      have inv:=time.2.1
      have powp:0<‖t z‖^a:=pow_pos nn _
      rw [inv_le_iff_one_le_mul₀ powp] at inv
      dsimp only [ξ];field_simp; nlinarith [mul_le_mul_of_nonneg_left inv ep.le]
    have newcap:8*(η₀/D z)≤η*‖t z‖^d:=by
      have inv:=time.2.2
      have powp:0<‖t z‖^d:=pow_pos nn _
      rw [inv_le_iff_one_le_mul₀ powp] at inv
      dsimp only [η₀];field_simp; nlinarith [mul_le_mul_of_nonneg_left inv ηp.le]
    have dsmall:exp (-(c*D z))≤η₀/D z:=by simpa using (div_lt_iff₀ (div_pos η₀p newLarge)).mp tiny |>.le
    have bound:=pay (slot z) nt (norm.le.trans (min_le_right ..)) (norm.le.trans (min_le_left ..)) op sub an ap ag active (B z) coord (div_pos η₀p newLarge) rsmall oldrad oldcap newcap (exp_pos _).le dsmall hp em inner land
    simpa only [PatchBank.tail_apply] using bound
  · exact atop.eventually_ge_atTop 0
end EAC.ResultI.Weighted15.Divisor16
end
