module
public import ECCountStageMass16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 4000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_second_measure (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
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
        stageConclusion w v A C Q.coeff.support hs p f (fun t z=>physicalCut A C Q (graph (restored w t z))) r) ∧
      (∀(P:LaurentRing (Clock.T B.L) b)(D:ResidualPresentation A B P)(hs:P.coeff.support.Nonempty),
        ∃p:Presentation n k,properDepth (q:=q) A p∧
        stageConclusion w v A C P.coeff.support hs p f (fun t z=>D.atPoint C t (restored w t z)) r):=by
  have cb:RowBudget w C w.b:=by intro i j ne;unfold scaleWeights;split <;> first | exact w.gap.le | rfl
  obtain ⟨u,up,data⟩:=source_deficit_sets hq sf st w wb v vi A C ai sat kp kn low high L pf ker ord
  obtain ⟨e,ep,upper,upper'⟩:=source_upper_on_newton (q:=q) w v vi A C ord
  obtain ⟨left,both,readSlow,readMark,readQ,readP⟩:=original_signed_rows (q:=q) w A C w.b w.a w.gap.le ord cb
  obtain ⟨r,rp,price⟩:=stage_from_physical (q:=q) w v vi code A C (bothRows A) (bothRows C) left both cb up ep
  refine ⟨r,rp,?_⟩;intro B jets f
  obtain ⟨qd,pd⟩:=data B jets
  have fenc:FlatWritten w (bothRows A) f:=readMark (rawSlow A L.eqn)
  have fa(t:ℂ)(x:Vec 2)(nt:t≠0)(an:AnalyticAt ℂ w.s (t,x)):AnalyticAt ℂ (f t) x:=mark_analytic w nt an A (rawSlow A L.eqn)
  constructor
  · intro Q hs
    obtain ⟨p,np,iso⟩:=qd Q hs
    refine ⟨p,np,price _ hs p f _ fenc (readMark p) (readQ Q) ?_ iso (upper Q hs)⟩
    exact fun t x nt an=>⟨fa t x nt an,printed_vec_hol w A C Q nt an⟩
  · intro P D hs
    obtain ⟨p,np,iso⟩:=pd P D hs
    refine ⟨p,np,price _ hs p f _ fenc (readMark p) (readP B P D) ?_ iso (upper' B P D hs)⟩
    exact fun t x nt an=>⟨fa t x nt an,D.holomorphic w C nt an⟩
end EAC.ResultI.Weighted15.Divisor16
end
