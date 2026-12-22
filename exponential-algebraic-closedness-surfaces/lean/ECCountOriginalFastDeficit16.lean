module
public import ECCountPrintedClockDeficit16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
open Set Filter Topology Algebra Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 EACJensen16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem original_fast_deficit (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(C:Rows b n)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(low:AtLeast V (EAC.joint A) (k+1))(high:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃j:Fin 2,∃r>0,∀(B:DifferentialLeaf (OldRing q A))(f:LaurentOver (baseRing q A) b),
      let P:=integralClock B (regularFast q A f)
      PriorJet (addRead q A) (mulRead q A) B (fun i=>rowSlot q A (C i)) P (freePoly w A (other j))→
      ∃m:PriorMark q A,∀ε>0,∃δ>0,∀γ:ℝ,∀ᶠY:ℝ in atTop,
      ∀t∈ball (0:ℂ) r,t≠0→‖t‖≤1→Y=‖t‖⁻¹→∀x∈ball (imagCenter v) r,
      let Z:=Y^w.a;let D:=Y^w.b;let g:=fixedMark w A (rawSlow A L.eqn) t
      let R:=fun y=>physicalCut A C f (graph (restored w t y))
      exp (-(γ*Z))≤‖fixedMark w A m.form t x‖→g x=0→
      ∃α∈f.coeff.support,let H:=(lin α (addMap C (restored w t x))).re
        (∀i∈f.coeff.support,(lin i (addMap C (restored w t x))).re≤H) ∧
        (‖R x‖≤exp (H-ε*D)→∃y:Vec 2,dist y x≤exp (-(δ*D)) ∧ g y=0 ∧ R y=0 ∧
          ∀ᶠu in 𝓝 y,g u=0→R u=0→u=y):=by
  obtain ⟨j,r₀,rp,H₀,hp,good⟩:=fixed_good_graph hq sf st w base v vi A C ai sat kp kn low high L pf ker ord
  obtain ⟨rh,rhp,hood⟩:=Metric.eventually_nhds_iff_ball.mp (w.hol _ vi).eventually_analyticAt
  let r:=min r₀ (rh/3)
  have rr:0<r:=lt_min rp (by positivity)
  have r0:r≤r₀:=min_le_left ..;have r1:r≤rh/3:=min_le_right ..
  refine ⟨j,r,rr,?_⟩;intro B f P jet
  let Q:=fun t y=>physicalCut A C f (graph (restored w t y))
  obtain ⟨d,dn,rd⟩:=printed_clock_graph w A C B f j
  obtain ⟨up,lo,clean,all⟩:=read_graph_deficit w A C B P Q j d dn (fun M s hs=>rd M s hs) jet
  have supp:P.coeff.support=f.coeff.support:=printed_clock_support A B f
  obtain ⟨m,choose⟩:=good up lo clean
  refine ⟨m,?_⟩;intro ε ep
  obtain ⟨δ,dp,run⟩:=all ε ep
  refine ⟨δ,dp,?_⟩;intro γ
  obtain ⟨c,cp,get⟩:=choose γ
  have shrink:∀ᶠY:ℝ in atTop,exp (-(δ*Y^w.b))<r:=by
    have large:=((tendsto_pow_atTop (α:=ℝ) (w.pos.trans w.gap).ne').const_mul_atTop dp)
    exact ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp large)).eventually (eventually_lt_nhds rr))
  filter_upwards [get,run c cp H₀ hp.le,shrink] with Y prep force small
  intro t ht tn ts time x hx Z D g R nondeep hit
  obtain ⟨T,tp,M,ρ,cost,rad,buf,marks⟩:=prep t (ball_subset_ball r0 ht) tn ts time x (ball_subset_ball r0 hx) nondeep hit
  obtain ⟨α,αp,lead,root⟩:=force t x T g M ρ tp cost rad buf marks
  rw [supp] at αp lead
  refine ⟨α,αp,?_⟩;intro H;refine ⟨lead,?_⟩;intro lowR
  obtain ⟨s,hs,dist0,slow,fast,ord0⟩:=root lowR
  have ρp:0<ρ:=(exp_pos _).trans_le rad
  have sb:s∈ball (0:ℂ) (1/(16*T^3)):=ball_subset_ball (show ρ≤1/(16*T^3) by linarith) hs
  have hy:dist (M.h s) (imagCenter v)<rh:=by linarith [dist_triangle (M.h s) x (imagCenter v),mem_ball.mp hx]
  have ht':dist t 0<rh:=by linarith [mem_ball.mp ht]
  have an:AnalyticAt ℂ w.s (t,M.h s):=hood _ (by rw [mem_ball,Prod.dist_eq,max_lt_iff];exact ⟨ht',hy⟩)
  exact ⟨_,dist0,slow,fast,M.isolated_pair sb R (printed_vec_hol w A C f tn an) ord0⟩
end EAC.ResultI.Weighted15.Block16
end
