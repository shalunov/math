module
public import StrictFirstAperture16
public import StrictFirstTimePitch16
public import WeightedPencilArea16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Algebra Metric Function MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Block16 EACJensen16 EACJensen16.Raw16 AffineSlice
variable {n b:ℕ}{V:Set (Point n)}
theorem first_paid_tail (sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(H:Rows b n)(ord:RowBudget w H w.a):
    ∃R₀>0,∀R:ℝ,0<R→R≤R₀→let U:=ball (planeCenter v) (6*R);let T:=closedBall (planeCenter v) R
      ∀c:ℂ,∀B:∀z:ℂ,PatchBank (equation (shear c) z) (regularCurve (equation (shear c) z) U),
      (∀u i,∀z∈(B u).P i,∃j:Bool,((B u).C i).τ=coordL j)→
      ∀(p:Ring w),p≠0→∀Z:MvPolynomial (RawVars 3 n b) ℂ,∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→tsupport χ⊆U→
      let G:=flatRead (jointPhysical w) H Z
      ∀E:ℂ→Set Plane,(∀ᶠt:ℂ in 𝓝[≠]0,MeasurableSet (E t) ∧E t⊆T)→
      (∃δ>0,∀m:ℕ,∀ᶠt:ℂ in 𝓝[≠]0,∀u:ℂ,∀x∈E t∩regularCurve (pencilEq c u) U,
        exp (-(m:ℝ)*depth t)<‖oldFlat w p t x‖→∃y,dist x y≤exp (-(δ*lineScale w.a t)) ∧pencilEq c u y=0∧G t y=0∧
          (∀ᶠz in 𝓝 y,pencilEq c u z=0→G t z=0→z=y))→
      ∀s>0,∀ᶠt:ℂ in 𝓝[≠]0,(∫⁻z,(B z).area (E t))≤ENNReal.ofReal s ∧
        (∫⁻z,(B z).darg χ (G t) (E t))≤ENNReal.ofReal (s*lineScale w.a t):=by
  obtain ⟨R₁,r₁,analytic⟩:=shared_analytic sf w wb v vi
  obtain ⟨R₂,ε,η,r₂,ep,yp,geo⟩:=affine_price w v vi code H ord
  refine ⟨min R₁ R₂,lt_min r₁ r₂,?_⟩;intro R rp rr U T c B coord p pn Z χ sc hc su G E em roots
  obtain ⟨A,J,K,af,jf,kf,price⟩:=geo R rp (rr.trans (min_le_right ..)) c p Z sc hc
  obtain ⟨small,hol⟩:=analytic R rp (rr.trans (min_le_left ..))
  obtain ⟨m,zero⟩:=small p pn
  obtain ⟨δ,dp,deep⟩:=roots
  let W:=closedBall (planeCenter v) (4*R)
  have wu:W⊆U:=closedBall_subset_ball (by linarith)
  let h:=fun t:ℂ=>exp (-(m:ℝ)*depth t)
  let bad:=fun (_:Unit) (t:ℂ)=>W∩depthRegion U (oldFlat w p t) (h t)
  have bm(u:Unit):∀ᶠt:ℂ in 𝓝[≠]0,MeasurableSet (bad u t):=hol.mono fun t h₁=>measurableSet_closedBall.inter (depthRegion_meas isOpen_ball (h₁.2 p).continuousOn _)
  have old(s:ℝ)(sp:0<s):∃u:Unit,∀ᶠt:ℂ in 𝓝[≠]0,volume (U∩bad u t)≤ENNReal.ofReal s:=by
    refine ⟨(),?_⟩;filter_upwards [zero.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr sp))] with t low
    apply le_trans _ low.le;apply measure_mono;intro x hx;exact ⟨hx.2.1,hx.2.2.2⟩
  have ag:∀ᶠt:ℂ in 𝓝[≠]0,AnalyticOnNhd ℂ (G t) U:=hol.mono fun t hit x hx=>flat_hol w H Z t x (hit.1 x hx)
  have ticks:=simultaneous_pitches w.pos rp ep yp dp
  obtain ⟨atop,dtop,_⟩:=time_separation w.pos 0
  exact AffineSlice.full_tail (shear c) isOpen_ball measurableSet_closedBall (isCompact_closedBall ..) B G sc depth (lineScale w.a) E bad
    (em.mono fun _ h=>h.1) bm (ag.mono fun _ h x hx=>h x (su hx)) (by positivity : 0<η/8) (by positivity : 0<ε/8) dp
    (first_pitch_ratio w.pos) dtop (atop.eventually_ge_atTop 0) af jf kf old (fun _=>by
      filter_upwards [ticks,hol,ag,em,deep m] with t tick hol ag ev near;intro z
      obtain ⟨nt,sz,tr,rp',step,wide,small',width,nd,dr⟩:=tick
      have get:=price z nt sz tr isOpen_ball wu (hol.2 p) ag (B z) (coord z) rp' step wide small' width nd dr (exp_pos _).le ev.1 ev.2 (near z)
      rw [←(B z).tail_apply χ (G t) (η/8/lineScale w.a t) (E t)];exact get)
end EAC.ResultI.Weighted15.Divisor16
end

