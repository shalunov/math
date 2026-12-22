module
public import ECCountPhysicalActiveBanks16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1050000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def sourceLimit (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n)(S:Finset (Row b))(ne:S.Nonempty)
    (p:Presentation n k)(f g:ℂ→Vec 2→ℂ)(r:ℝ):Prop:=
  ∀R:ℝ,0<R→R≤r→let U:=ball (planeCenter v) (5*R);let W:=closedBall (planeCenter v) (4*R);let T:=closedBall (planeCenter v) R
  ∀(B:∀Y,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U)),
  (∀Y i,∀x∈(B Y).P i,∃j:Bool,((B Y).C i).τ=coordL j)→
  (∃β:ℝ,0≤β∧∀ᶠY:ℝ in atTop,(B Y).area W≤ENNReal.ofReal (β*Y^w.a))→depthNoncapture w A p U W B→
  ∀χ:Plane→ℝ,ContDiff ℝ 2 χ→HasCompactSupport χ→(∀x,0≤χ x)→tsupport χ⊆T → originalMassLimit w C S ne f g U B χ
theorem remove_chart_premise (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n){S:Finset (Row b)}(ne:S.Nonempty)
    {p:Presentation n k}{f g:ℂ→Vec 2→ℂ}{r s:ℝ}(rpos:0<r)(spos:0<s)
    (active:∀ᶠY:ℝ in atTop,∀x∈ball (planeCenter v) s,¬vectorRead f Y=ᶠ[𝓝 x]0)
    (run:stageConclusion w v A C S ne p f g r):sourceLimit w v A C S ne p f g (min r (s/5)):=by
  intro R rp le U W T B cb tot small χ sc hc nn su
  have sr:5*R≤s:=by linarith [le.trans (min_le_right r (s/5))]
  apply run R rp (le.trans (min_le_left ..)) B χ sc hc nn su _ tot small
  filter_upwards [active] with Y act
  exact ⟨fun x xm _=>act x (ball_subset_ball sr xm),cb Y⟩
theorem original_second_limit (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(C:Rows b n)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(low:AtLeast V (EAC.joint A) (k+1))(high:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a) (code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    ∃r>0,∀(B:DifferentialLeaf (OldRing q A)),
      (∀P:LaurentRing (Clock.T B.L) b,P≠0→∀W:Polynomial (OldRing q A),
        PriorJet (addRead q A) (mulRead q A) B (fun i=>rowSlot q A (C i)) P W)→
      let f:=fixedMark w A (rawSlow A L.eqn)
      (∀Q:LaurentOver (baseRing q A) b,∀hs:Q.coeff.support.Nonempty,∃p:Presentation n k,properDepth (q:=q) A p∧
        sourceLimit w v A C Q.coeff.support hs p f (fun t z=>physicalCut A C Q (graph (restored w t z))) r) ∧
      (∀(P:LaurentRing (Clock.T B.L) b)(D:ResidualPresentation A B P)(hs:P.coeff.support.Nonempty),
        ∃p:Presentation n k,properDepth (q:=q) A p∧
        sourceLimit w v A C P.coeff.support hs p f (fun t z=>D.atPoint C t (restored w t z)) r):=by
  obtain ⟨r,rp,src⟩:=original_second_measure hq sf st w wb v vi A C ai sat kp kn low high L pf ker ord code
  obtain ⟨s,sp,all⟩:=physical_slow_active hq sf w wb v vi A ai
  let f:=fixedMark w A (rawSlow A L.eqn)
  have active:∀ᶠY:ℝ in atTop,∀x∈ball (planeCenter v) s,¬vectorRead f Y=ᶠ[𝓝 x]0:=
    all.mono fun _ a x h=>a x h L.eqn (nonzero_generator L pf.ne_zero)
  refine ⟨min r (s/5),lt_min rp (by positivity),?_⟩;intro B jets fold
  obtain ⟨fast,res⟩:=src B jets
  constructor
  · intro Q hs;obtain ⟨p,np,run⟩:=fast Q hs
    exact ⟨p,np,remove_chart_premise w v A C hs rp sp active run⟩
  · intro P D hs;obtain ⟨p,np,run⟩:=res P D hs
    exact ⟨p,np,remove_chart_premise w v A C hs rp sp active run⟩
end EAC.ResultI.Weighted15.Divisor16
end
