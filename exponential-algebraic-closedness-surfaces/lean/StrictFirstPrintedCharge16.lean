module
public import StrictFirstDegreeCollar16
public import ECCountFirstExplicitMask16
@[expose] public section
noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Algebra Polynomial Matrix Metric Real MeromorphicOn
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem first_printed_charge (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(A:Rows k n)(ai:Indep A)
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
          ∃e∈Icc a (a+1),(N:ℤ)≤∑ᶠs,divisor (physicalValue w c z A P) (closedBall 0 (exp (-e*lineScale w.a t))) s:=by
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨R,rp,cap⟩:=charged_aperture w v A sf wb vi ord
  obtain ⟨O,o,oo,arc⟩:=physical_line_arc sf w wb v vi
  obtain ⟨l,lp,inside⟩:=Metric.mem_nhds_iff.mp o
  obtain ⟨bad,ct,G,irr,data⟩:=first_physical_explicit hq sf w wb A ai L pr ker
  refine ⟨min R l,lt_min rp lp,bad,ct,?_⟩
  intro M mn c nc
  obtain ⟨H,nd,extra,en,read,more⟩:=data M mn
  obtain ⟨C,d₀,sel⟩:=more c nc
  refine ⟨C,d₀,?_⟩;intro d hd
  obtain ⟨N,np,P,pn,big,wide,cols⟩:=sel d hd
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero np.ne'
  obtain ⟨h,hn,a,ap,Q,qp,clock⟩:=cap c cols big extra en
  refine ⟨j+1,np,P,pn,wide,h,hn,a,ap,Q,qp,?_⟩;intro m
  filter_upwards [clock m,self_mem_nhdsWithin] with t hit nz
  intro z hz e prior gz sm
  obtain ⟨p⟩:=arc z (inside (ball_subset_ball (min_le_right ..) hz)) (e ▸ (show t≠0 from nz)) c
  obtain ⟨ne,charge⟩:=hit z (ball_subset_ball (min_le_left ..) hz) e prior
  have rd:=(p.read_all w c z (k:=k)).self_of_nhds.1
  obtain ⟨rf,rm⟩:=read p (by rwa [rd])
  apply charge
  · rw [←(p.physical_value w c z A G).self_of_nhds];exact rf.trans gz
  · rw [←(p.physical_value w c z A H).self_of_nhds];change ‖p.value _ _ _ 0‖≤_
    rw [rm,e];exact sm
end EAC.ResultI.Weighted15.Block16
end
