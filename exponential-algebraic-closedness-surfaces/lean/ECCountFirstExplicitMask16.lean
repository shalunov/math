module
public import ECCountFirstSourcePair16
public import StrictFirstAllSlopes16
@[expose] public section
noncomputable section
set_option maxHeartbeats 450000
open Set Filter Topology Algebra Polynomial AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread Wronskian16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem first_physical_explicit (hq:Generic V q)(sf:Surface V)(w:WeightedContact V)(wb:w.onBase)(A:Rows k n)(ai:Indep A)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)(pr:Prime F)
    (ker:∀G,relativeEval hq sf.1.1 (noneRows n) A G=0↔F∣G):
    letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
    ∃T:Set ℂ,T.Countable ∧ ∃G:LaurentRing (Jfield V) k,Irreducible G ∧
      ∀M:Presentation n k,M.map (MvPolynomial.aeval (R:=ℂ) (oldSlot q A)).toRingHom≠0 →
        ∃H:LaurentRing (Jfield V) k,(¬G∣H) ∧∃h:Ring w,h≠0∧
        (∀{z c}(j:PlaneArc w c z),j.η 0 h≠0→j.value (Qread w) A G 0=physicalCut (noneRows n) A L.eqn (graph (jointPhysical w z)) ∧
           j.value (Qread w) A H 0=ambientRead A M (z 0) (jointPhysical w z)) ∧
        ∀c∉T,∃C d₀:ℕ,∀d≥d₀,∃N:ℕ,0<N ∧∃P:LaurentRing (Jfield V) k,P≠0 ∧ LargeJet w c A P ∧
          (∀μ∈P.coeff.support,(∀i,μ i≤0) ∧(∑i,|μ i|)*(d+1:ℕ)≤C*N) ∧PhysicalColumns w c A G H P N:=by
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ (Pivot15.additive_prime sf.1.2.1)
  obtain ⟨T,ct,bank⟩:=all_slices sf w wb A ai
  obtain ⟨e,read⟩:=additive_field_equiv hq (Pivot15.additive_prime sf.1.2.1)
  let raw:=includeCoeffs q (noneRows n) k L.eqn
  let ch:=changedClock e.symm k
  let G:=ch (clockMap raw)
  have irr:Irreducible raw:=by
    rw [show raw=single 0 (algebraMap _ (slowField q (noneRows n)) L.mul)*F from L.numerator]
    apply (irreducible_isUnit_mul (unit_single' 0 ?_)).mpr pr.irreducible
    intro eq;apply L.mul_ne;apply Subtype.ext;exact congrArg (fun u:slowField q (noneRows n)=>u.val) eq
  have ig:Irreducible G:=(MulEquiv.irreducible_iff (f:=ch.toMulEquiv)).mpr (clock_irreducible irr)
  refine ⟨T,ct,G,ig,?_⟩
  intro M np
  have nd:=firstLift_nondvd hq sf.1.1 A L ker M np
  let H:=ch (clockLaurent ((firstLift q A M).map (includeCoeffs q (noneRows n) k)))
  have nr:¬G∣H:=fun dv=>nd ((map_dvd_iff ch).mp dv)
  obtain ⟨h,nh,vals⟩:=first_source_pair hq w e read A L.eqn M
  refine ⟨H,nr,h,nh,vals,?_⟩;intro c nc
  obtain ⟨C,d₀,rest⟩:=(bank c nc).2 G H ig nr
  refine ⟨C,d₀,?_⟩;intro d hd
  obtain ⟨N,npos,P,np,wid,col⟩:=rest d hd
  exact ⟨N,npos,P,np,(bank c nc).1 P np,wid,col⟩
end EAC.ResultI.Weighted15.Block16
end
