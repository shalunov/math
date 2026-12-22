module
public import StrictFirstTrueSlice16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1800000
open Set Filter Topology Algebra Polynomial Matrix Metric Real MeromorphicOn MeasureTheory Function
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16 EACJensen16.OldGrowth Divisor16
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def firstBadSet (w:WeightedContact V)(A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(M:Presentation n k)
    (h:Ring w)(v:Fin 2→ℝ)(R c₀:ℝ)(c u t:ℂ)(m:ℕ):Set ℂ:=
  {x | let p:=pencilLift c u x
       let g:=printedPlane w (noneRows n) A f t
       p∈closedBall (planeCenter v) R ∧ 0<(analyticOrderAt (g∘pencilLift c u) x).toNat ∧g p=0 ∧
         exp (-(m:ℝ)*depth t)≤‖atom w c (vecClock (t,p)) h 0‖ ∧‖ambientRead A M t (jointPhysical w (vecClock (t,p)))‖≤exp (-c₀*lineScale w.a t)}
def firstBadMass (w:WeightedContact V)(A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(M:Presentation n k)
    (h:Ring w)(v:Fin 2→ℝ)(R Q:ℝ)(c u t:ℂ)(m:ℕ):ℝ≥0∞:=
  ∑' x:↥(firstBadSet w A f M h v R Q c u t m),((analyticOrderAt (printedPlane w (noneRows n) A f t∘pencilLift c u) x.val).toNat:ℝ≥0∞)
theorem total_from_finite {Y:Type*}(f:Y→ℝ≥0∞)(N L:ℝ≥0∞)(h:∀{n:ℕ}(x:Fin n→Y),Injective x→N*(∑i,f (x i))≤L):
    N*(∑'y,f y)≤L:=by
  classical
  rw [←ENNReal.tsum_mul_left,ENNReal.tsum_eq_iSup_sum];apply iSup_le;intro s
  let e:Fin s.card≃↥s:=(Fintype.equivFinOfCardEq (by simp)).symm
  let x:Fin s.card→Y:=fun i=>(e i).val
  have b:=h x (fun i j q=>e.injective (Subtype.ext q))
  rw [←Finset.mul_sum,←Finset.sum_coe_sort]
  apply le_trans _ b
  exact le_of_eq (congrArg (N*·) (Fintype.sum_equiv e.symm _ _ (fun i=>by simp [x])))
theorem integrated_first_bad_mass (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(A:Rows k n)(ai:Indep A)
    (ord:∀i j,(A*w.H) i j≠0→scaleWeights w j≤w.a)(v:Fin 2→ℝ)(vi:imagCenter v∈w.O)(code:CodedPuncturedAt (jointPhysical w) (Freeze15.center v))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(pr:Prime F)
    (ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃bad:Set ℂ,bad.Countable ∧∀c∉bad,∃R>0,∃cap:ℕ,∀M:Presentation n k,M.map (MvPolynomial.aeval (R:=ℂ) (oldSlot q A)).toRingHom≠0→
      ∃C d₀:ℕ,∀d≥d₀,∃N:ℕ,0<N ∧∃P:LaurentRing (Jfield V) k,P≠0 ∧
        (∀μ∈P.coeff.support,(∀i,μ i≤0) ∧(∑i,|μ i|)*(d+1:ℕ)≤C*N) ∧
        ∃h:Ring w,h≠0 ∧∃Q>0,∀m:ℕ,∀ᶠt:ℂ in 𝓝[≠] 0,∀ν:Measure ℂ,
          (N:ℝ≥0∞)*(∫⁻u,firstBadMass w A L.eqn M h v R Q c u t m ∂ν)≤
            (cap:ℝ≥0∞)*(∫⁻u,fullRegionMass (pencilEq c u) (residualPlane w A P t) (closedBall (planeCenter v) (2*R)) ∂ν):=by
  classical
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨bad,ct,bk⟩:=true_first_slice hq sf w wb A ai ord v vi code L pr ker
  refine ⟨bad,ct,?_⟩;intro c nc;obtain ⟨R,rp,cap,proof⟩:=bk c nc
  refine ⟨R,rp,cap,?_⟩;intro M mn;obtain ⟨C,d₀,sel⟩:=proof M mn
  refine ⟨C,d₀,?_⟩;intro d hd;obtain ⟨N,np,P,pn,sz,h,hn,Q,qp,ev⟩:=sel d hd
  refine ⟨N,np,P,pn,sz,h,hn,Q,qp,?_⟩;intro m
  filter_upwards [ev m] with t charge;intro ν
  rw [←lintegral_const_mul' _ _ (by simp),←lintegral_const_mul' _ _ (by simp)];apply lintegral_mono;intro u
  apply total_from_finite;intro g x xi
  exact charge u _ (fun i j e=>xi (Subtype.ext e)) (fun i=>(x i).property)
end EAC.ResultI.Weighted15.Block16
end
