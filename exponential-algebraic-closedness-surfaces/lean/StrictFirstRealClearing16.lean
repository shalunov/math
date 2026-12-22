module
public import StrictFirstPrintedCharge16
public import StrictFirstUniformClear16
@[expose] public section
noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Algebra Polynomial Matrix Metric Real MeromorphicOn
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem first_cleared_charge (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(A:Rows k n)(ai:Indep A)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(pr:Prime F)
    (ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃δ>0,∃bad:Set ℂ,bad.Countable ∧∀M:Presentation n k,M.map (MvPolynomial.aeval (R:=ℂ) (oldSlot q A)).toRingHom≠0→
      ∀c∉bad,∃C d₀:ℕ,∀d≥d₀,∃N:ℕ,0<N ∧∃P:LaurentRing (Jfield V) k,P≠0 ∧
        (∀μ∈P.coeff.support,(∀i,μ i≤0) ∧(∑i,|μ i|)*(d+1:ℕ)≤C*N) ∧
        ∃h:Ring w,h≠0 ∧∃a>0,∃Q>0,∀m:ℕ,∀ᶠt:ℂ in 𝓝[≠] 0,∀z∈ball (center v) δ,z 0=t→
          exp (-(m:ℝ)*depth t)≤‖atom w c z h 0‖→physicalCut (noneRows n) A L.eqn (graph (jointPhysical w z))=0→
          ‖ambientRead A M t (jointPhysical w z)‖≤exp (-Q*lineScale w.a t)→
          ∃e∈Icc a (a+1),(N:ℤ)≤∑ᶠs,divisor (clearedLine w c z A P) (closedBall 0 (exp (-e*lineScale w.a t))) s:=by
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨R,rp,bad,ct,bank⟩:=first_printed_charge hq sf w wb A ai ord v vi L pr ker
  obtain ⟨l,lp,prep⟩:=uniform_clear w v A sf wb vi ord
  refine ⟨min R l,lt_min rp lp,bad,ct,?_⟩;intro M mn c nc
  obtain ⟨C,d₀,sel⟩:=bank M mn c nc
  refine ⟨C,d₀,?_⟩;intro d hd
  obtain ⟨N,np,P,pn,wide,extra,en,a,ap,Q,qp,cost⟩:=sel d hd
  obtain ⟨h,hn,go⟩:=prep c P extra en
  refine ⟨N,np,P,pn,wide,h,hn,a,ap,Q,qp,?_⟩;intro m
  obtain ⟨m',near⟩:=go m
  filter_upwards [near a ap,cost m'] with t near cost
  intro z hz e lower gz small
  obtain ⟨full,charges⟩:=near z (ball_subset_ball (min_le_right ..) hz) e lower
  obtain ⟨j,ji,num⟩:=cost z (ball_subset_ball (min_le_left ..) hz) e full gz small
  exact ⟨j,ji,(charges j ji.1).symm ▸ num⟩
end EAC.ResultI.Weighted15.Block16
end
