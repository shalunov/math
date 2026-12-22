module
public import ECCountSparseDivisor16
public import StrictCodePacking16
public import StrictCanonicalBadMass16
public import StrictUniformAmbientCharge16
public import StrictUniformPriorFactors16
@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
open Set Filter Topology Algebra Metric Matrix Real MeromorphicOn
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Leaf16.Clock Leaf16.Spread Leaf16.Spread.OldArc StrictCone Freeze15
open EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k b:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem adjustable_bad_mass_at_code (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(base:w.onBase)
    (v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(code:Phase15.CodedPuncturedAt (jointPhysical w) (Freeze15.center v))(A:Rows k n)(E:Rows n k)(C:Rows b n)(D:Rows n b)(split:E*A+D*C=1)
    (ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀T,relativeEval hq sf.1.1 (noneRows n) A T=0↔F∣T)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)
(g:LaurentOver (baseRing q A) b):
    ∃R₀>0,∃cap:ℕ,∀R:ℝ,0<R→R≤R₀→
    ∀(B:DifferentialLeaf (OldRing q A))(e:FractionRing (OldRing q A) ≃ₐ[ℂ] slowField q A)
      (comm:∀a:OldRing q A,e (fracIn a)=a.val)(p:MvPolynomial (Coord n) ℂ)(P:LaurentRing (T B.L) b)(N:ℕ),
      (∀W:Polynomial (OldRing q A),Charged (addRead q A) (mulRead q A) B (fun i=>rowSlot q A (C i)) W P
      (clockMap (leafChange B e (includeCoeffs q A b g))) (clockMap (leafChange B e (MvPolynomial.aeval (inverseCoordinates q A E D) p))) N)→
      ∃m₀:PriorMark q A,∃d>0,∀γ:ℝ,∀ᶠt:ℂ in 𝓝[≠] 0,
      let F:=printedPlane w (noneRows n) A L.eqn t;let G:=printedPlane w A C g t
      let Z:=fun y:Divisor16.PhysPlane=>(residualPresentation A B P).atPoint C t (restored w t (Divisor16.pairVec y))
      (N:ℝ≥0∞)*Divisor16.fullRegionMass F G (badSet w A C L.eqn g p m₀ (imagCenter v) R γ d t)≤(cap:ℝ≥0∞)*Divisor16.fullRegionMass F Z {y|Divisor16.pairVec y∈Metric.ball (imagCenter v) (2*R)}:=by
  obtain ⟨ε,ep,U,un,op,O,onb,oo,cap,loc⟩:=local_pack_at_code w v vi code A C L.eqn g
  obtain ⟨j,r,rp,deep⟩:=uniform_depth_charge hq sf st w base v vi A E C D split ai sat kp kn lo hi L pf ker ord
  obtain ⟨R,Rp,rs,hood⟩:=root_collar w v vi un onb rp
  refine ⟨R,Rp,cap,?_⟩
  intro s sp sr B e comm p P N ch
  obtain ⟨m₀,u,up,d,dp,run⟩:=deep B e comm g p P N ch
  exact ⟨m₀,d,dp,mass_from_depth w A C L.eqn g ep loc (imagCenter v) sp (by linarith : 3*s≤r) (fun t tm x xm=>hood t (ball_subset_ball sr tm) x (ball_subset_ball (by linarith) xm)) B P N j u d up m₀ p run⟩
end EAC.ResultI.Weighted15.Block16
end


