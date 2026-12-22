module
public import StrictFirstErrorJoin16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Algebra Metric Function MeasureTheory MvPolynomial Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Block16 Wronskian16 EACJensen16 EACJensen16.Raw16
variable {n k:ℕ}{V:Set (Point n)}
def FirstError (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(R:ℝ)(c:ℂ)(S:Finset (Row k))(ne:S.Nonempty)(G:ℂ→Plane→ℂ):Prop:=
  let U:=ball (planeCenter v) (6*R);let T:=closedBall (planeCenter v) R
  ∀B:∀z:ℂ,PatchBank (equation (shear c) z) (regularCurve (equation (shear c) z) U),
    (∀u i,∀q∈(B u).P i,∃j:Bool,((B u).C i).τ=coordL j)→
    ∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→(∀x,0≤χ x)→tsupport χ⊆T→∀u>0,∀ᶠt:ℂ in 𝓝[≠]0,
    (∫⁻z,ENNReal.ofReal |error (shear c) B (G t) χ (fun q=>unscaledHeight w A S ne t q/lineScale w.a t) (lineScale w.a t) z|)≤ENNReal.ofReal u
theorem first_engine (sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(A:Rows k n)(ord:RowBudget w A w.a)
    {l₁ l₂:ℝ}(lp:0<l₁)(lq:0<l₂):
    ∃r₀>0,∀R:ℝ,0<R→R≤r₀→∀c:ℂ,∀S:Finset (Row k),∀ne:S.Nonempty,∀(g:Vec 3→ℂ→ℂ)(G:ℂ→Plane→ℂ),
      (∃Z:MvPolynomial (RawVars 3 n (k+k)) ℂ,∀t,flatRead (jointPhysical w) (bothRows A) Z t=G t)→
      LevelRead c g G→IsolatedTrack w v A l₁ c S g→UpperTrack w v A l₂ c S g→FirstError w v A R c S ne G:=by
  obtain ⟨p₀,pp,price⟩:=first_paid_tail sf w wb v vi code (bothRows A) (both_budget ord)
  obtain ⟨r₁,rp₁,hit⟩:=track_hits w v A lp
  obtain ⟨r₂,rp₂,height⟩:=track_height w v vi A ord
  obtain ⟨r₃,rp₃,analytic⟩:=shared_analytic sf w wb v vi
  obtain ⟨r₄,rp₄,land⟩:=static_collar v (ball_mem_nhds (Freeze15.center v) lq) (univ_mem (f:=𝓝 ((0:ℂ),imagCenter v)))
  refine ⟨min p₀ (min r₁ (min r₂ (min r₃ r₄))),lt_min pp (lt_min rp₁ (lt_min rp₂ (lt_min rp₃ rp₄))),?_⟩
  intro R rp limits c S ne g G raw lev low up
  let U:=ball (planeCenter v) (6*R);let T:=closedBall (planeCenter v) R
  dsimp only [FirstError];intro B coord χ sc hc nn su
  obtain ⟨Z,zr⟩:=raw
  have m₀:=le_min_iff.mp limits;have m₁:=le_min_iff.mp m₀.2;have m₂:=le_min_iff.mp m₁.2;have m₃:=le_min_iff.mp m₂.2
  have inside:T⊆U:=closedBall_subset_ball (by linarith)
  have hol:=(analytic R rp m₃.1).2
  have hG:∀ᶠt:ℂ in 𝓝[≠]0,AnalyticOnNhd ℂ (G t) U:=hol.mono fun t ok x hx=>by rw [←zr t];exact flat_hol w _ Z t x (ok.1 x hx)
  have hH:∀ᶠt:ℂ in 𝓝[≠]0,ContinuousOn (unscaledHeight w A S ne t) U:=by
    filter_upwards [hol] with t ok;intro x hx
    have j:AnalyticAt ℂ (fun y:Plane=>jointPhysical w (vecClock (t,y))) x:=((ok.1 x hx).comp (vecClock_analytic (t,x))).comp (analyticAt_const.prod analyticAt_id)
    have cont:Continuous (addMap A):=by rw [show addMap A=⇑(integralRows A).toContinuousLinearMap from funext (fun z=>(integralRows_apply A z).symm)];exact (integralRows A).toContinuousLinearMap.continuous
    exact ((newtonMax_cont S ne).continuousAt.comp (cont.continuousAt.comp j.continuousAt)).continuousWithinAt
  obtain ⟨L,lp',hs⟩:=height R rp m₂.1 S ne
  have bnd(t)(hh:∀x∈closedBall (planeCenter v) (4*R),|unscaledHeight w A S ne t x|≤L*lineScale w.a t)(x)(hx:x∈T):=hh x (closedBall_subset_closedBall (by linarith) hx)
  have upper(ε:ℝ)(ep:0<ε):∀ᶠt:ℂ in 𝓝[≠]0,∀x∈T,‖G t x‖≤exp (unscaledHeight w A S ne t x+ε*lineScale w.a t):=by
    filter_upwards [up ε ep,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) rp₄)] with t upper ht;intro x hx
    let u:=x.1+c*x.2;have ret:pencilLift c u x.2=x:=pencil_return c u x (sub_self _)
    have read:=lev t u x.2;rw [ret] at read;have origin:pencilPoint c u x.2 0=x:=by unfold pencilPoint;rw [add_zero,ret]
    obtain ⟨a,ha,att,mx⟩:=max_phase w c A S ne t x
    have ins:=(land (show ‖t‖≤r₄ from (show ‖t‖<r₄ by simpa using ht).le) x
      (closedBall_subset_closedBall (by linarith : R≤9*r₄) hx)).1
    have val:=upper (vecClock (t,x)) ins rfl _ mx;simpa only [read,Function.comp_apply,origin] using val
  obtain ⟨p,pn,act⟩:=hit R rp m₁.1 c S ne g G lev low hG
  apply joined_error w.pos (shear c) isOpen_ball (isCompact_closedBall ..) inside B sc hc nn su G (unscaledHeight w A S ne) (hG.and hH)
    ⟨L,lp',hs.mono (fun t h=>bnd t h)⟩ upper
  intro ε ep
  have pay:=price R rp m₀.1 c B coord p pn Z χ sc hc (su.trans inside)
  have read:flatRead (jointPhysical w) (bothRows A) Z=G:=funext zr
  rw [read] at pay
  apply pay (deficitSet T G (unscaledHeight w A S ne) (lineScale w.a) ε)
  · filter_upwards [hG,hH] with t ag ah;exact ⟨deficit_meas measurableSet_closedBall isOpen_ball inside G _ _ ε t ag.continuousOn ah,fun _ h=>h.1⟩
  · exact act ε ep
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end


