module
public import ECCountGuardedDeficitSet16
public import ECCountOriginalDeficit16
public import ECCountCommonJetCharge16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem source_deficit_sets (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(C:Rows b n)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(low:AtLeast V (EAC.joint A) (k+1))(high:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a):
    ∃r>0,∀(B:DifferentialLeaf (OldRing q A)),
      (∀P:LaurentRing (Clock.T B.L) b,P≠0→∀W:Polynomial (OldRing q A),
        PriorJet (addRead q A) (mulRead q A) B (fun i=>rowSlot q A (C i)) P W)→
      let f:=fixedMark w A (rawSlow A L.eqn)
      (∀Q:LaurentOver (baseRing q A) b,∀hs:Q.coeff.support.Nonempty,∃p:Presentation n k,properDepth (q:=q) A p∧
        isolatedOnDeficit w v A C Q.coeff.support hs p f (fun t z=>physicalCut A C Q (graph (restored w t z))) r) ∧
      (∀(P:LaurentRing (Clock.T B.L) b)(D:ResidualPresentation A B P)(hs:P.coeff.support.Nonempty),
        ∃p:Presentation n k,properDepth (q:=q) A p∧
        isolatedOnDeficit w v A C P.coeff.support hs p f (fun t z=>D.atPoint C t (restored w t z)) r):=by
  obtain ⟨j,r₁,h₁,first⟩:=original_fast_deficit hq sf st w wb v vi A C ai sat kp kn low high L pf ker ord
  obtain ⟨i,r₂,h₂,second⟩:=original_deficit hq sf st w wb v vi A C ai sat kp kn low high L pf ker ord
  obtain ⟨s,sp,c,_,mask⟩:=physical_prior_mask hq sf w wb v vi A ord L ker
  let r:=min (min r₁ s) (min r₂ s)
  refine ⟨r,lt_min (lt_min h₁ sp) (lt_min h₂ sp),?_⟩;intro B jets f
  constructor
  · intro Q hs
    let P:=integralClock B (regularFast q A Q)
    have ps:P.coeff.support=Q.coeff.support:=printed_clock_support A B Q
    have pn:P≠0:=by intro eq;rw [←ps,eq] at hs;simpa using hs
    obtain ⟨m,near⟩:=first B Q (jets P pn _)
    obtain ⟨p,good,use⟩:=mask m
    have root:=guarded_into_isolated w v A C hs h₁ sp use (R:=fun t z=>physicalCut A C Q (graph (restored w t z))) near
    refine ⟨p,good,?_⟩;intro ε ep
    obtain ⟨δ,dp,ok⟩:=root ε ep
    refine ⟨δ,dp,?_⟩;intro γ;filter_upwards [ok γ] with Y hit
    intro T U sub;exact hit T U (sub.trans (ball_subset_ball (min_le_left ..)))
  · intro P D hs
    have pn:P≠0:=by intro eq;rw [eq] at hs;simpa using hs
    obtain ⟨m,near⟩:=second B P D (jets P pn _)
    obtain ⟨p,good,use⟩:=mask m
    have root:=guarded_into_isolated w v A C hs h₂ sp use (R:=fun t z=>D.atPoint C t (restored w t z)) near
    refine ⟨p,good,?_⟩;intro ε ep
    obtain ⟨δ,dp,ok⟩:=root ε ep
    refine ⟨δ,dp,?_⟩;intro γ;filter_upwards [ok γ] with Y hit
    intro T U sub;exact hit T U (sub.trans (ball_subset_ball (min_le_right ..)))
end EAC.ResultI.Weighted15.Divisor16
end
