module
public import ECCountNestedTest16
public import ECCountAdjustableCharge16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1450000
open Set Filter Topology Metric Real MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Spread Leaf16.Spread.OldArc Leaf16.Clock StrictCone StrictCone.Freeze15 Block16 EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def residualPrice (w:WeightedContact V)(v:Fin 2→ℝ)(A:Rows k n)(C:Rows b n)(f:ℂ→Vec 2→ℂ)(s:ℝ): Prop:=
    let U:=ball (planeCenter v) (5*(3*s));let W:=closedBall (planeCenter v) (4*(3*s))
    ∀(bank:∀Y:ℝ,PatchBank (vectorRead f Y) (regularCurve (vectorRead f Y) U)),
    (∀Y i,∀x∈(bank Y).P i,∃j:Bool,((bank Y).C i).τ=coordL j)→
    (∃β:ℝ,0≤β∧∀ᶠY:ℝ in atTop,(bank Y).area W≤ENNReal.ofReal (β*Y^w.a))→∃h:ℝ,0≤h∧
    ∀(B:DifferentialLeaf (OldRing q A)),
    (∀P:LaurentRing (Clock.T B.L) b,P≠0→∀Z:Polynomial (OldRing q A),PriorJet (addRead q A) (mulRead q A) B (fun i=>rowSlot q A (C i)) P Z)→
    ∀(P:LaurentRing (Clock.T B.L) b)(D:ResidualPresentation A B P),P.coeff.support.Nonempty→
    ∃p:Presentation n k,properDepth (q:=q) A p ∧ (depthNoncapture w A p U W bank→
    ∀{d N c:ℕ}, (∀u∈P.coeff.support,(∑j,|u j|)*((d+1:ℕ):ℤ)≤(c:ℤ)*N)→∀ε:ℝ,0<ε→∀ᶠY:ℝ in atTop,
    fullRegionMass (vectorRead f Y) (vectorRead (fun t z=>D.atPoint C t (restored w t z)) Y)
      {y|pairVec y∈ball (imagCenter v) (2*s)} ≤ENNReal.ofReal ((h*c*N/(d+1)+ε)*(Y^w.a*Y^w.b)))
theorem original_residual_region (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(wb:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(A:Rows k n)(e:Fin b↪Fin n)(wt:∀i,scaleWeights w (e i)=w.b)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v)):
    let C:Rows b n:=selectRows e*w.U
    let f:ℂ→Vec 2→ℂ:=fixedMark w A (rawSlow A L.eqn)
    ∃r>0,∀s:ℝ,0<s→s≤r→
    residualPrice (q:=q) w v A C f s:=by
  intro C f
  obtain ⟨r,rp,lims⟩:=original_second_limit hq sf st w wb v vi A C ai sat kp kn lo hi L pf ker ord code
  obtain ⟨u,up,finite⟩:=physical_test_finite (b:=b) hq sf w wb v vi A ai
  obtain ⟨a,ap,caps⟩:=original_sparse_mass w v vi
  refine ⟨min r (min u a)/4,by positivity,?_⟩;intro s sp sm
  unfold residualPrice
  intro U W bank coord total
  obtain ⟨β,bp,area⟩:=total
  have sr:3*s≤r:=by linarith [min_le_left r (min u a)]
  have su:3*s<u:=by linarith [(min_le_right r (min u a)).trans (min_le_left u a)]
  have sa:3*s<a:=by linarith [(min_le_right r (min u a)).trans (min_le_right u a)]
  let T:=closedBall (planeCenter v) (3*s)
  let χ:Plane→ℝ:=enclosingTest v s sp
  obtain ⟨sc,hc,nn,supp,ones⟩:=enclosing_properties v s sp
  obtain ⟨h,hp,cap⟩:=caps sc hc β bp
  refine ⟨h,hp,?_⟩;intro B jets P D ne
  obtain ⟨p,pr,lim⟩:=(lims B jets).2 P D ne
  refine ⟨p,pr,?_⟩;intro nd d N c wid ε ep
  let g:=fun t z=>D.atPoint C t (restored w t z)
  have measure:originalMassLimit w C P.coeff.support ne f g U bank χ:=
    lim (3*s) (by positivity) sr bank coord ⟨β,bp,area⟩ nd χ sc hc nn supp
  have geo:T⊆W:=closedBall_subset_closedBall (by linarith : 3*s≤4*(3*s))
  have smArea:∀ᶠY:ℝ in atTop,(bank Y).area T≤ENNReal.ofReal (β*Y^w.a):=area.mono fun Y z=>(measure_mono geo).trans z
  have fin:∀ᶠY:ℝ in atTop,fullTestedMass (vectorRead f Y) (vectorRead g Y) (fun x=>ENNReal.ofReal (χ x))≠⊤:=
    finite.mono fun Y fns=>(fns L.eqn (nonzero_generator L pf.ne_zero) χ sc nn hc (supp.trans (closedBall_subset_ball su))).2 C B P D
  have carried:=cap T U measurableSet_closedBall supp (closedBall_subset_ball sa) e wt P.coeff.support ne wid f g bank smArea fin measure ε ep
  exact carried.mono fun Y pay=>(region_le_tested (χ:=χ) ones).trans pay
end EAC.ResultI.Weighted15.Divisor16
end
