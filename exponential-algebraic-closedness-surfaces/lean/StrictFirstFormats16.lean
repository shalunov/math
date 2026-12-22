module
public import StrictFirstIntegratedMass16
public import ECCountOriginalSignedRows16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial MvPolynomial Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Block16 Phase15 StrictCone StrictCone.Freeze15 Leaf16.First Wronskian16 Return14 Normal14
variable {n k b:ℕ}{V:Set (Point n)}
theorem encOn.clockMark (S:Set (Vec n))(H:Rows b n)(p:Polynomial (CoordRing S)):
    encOn H (fun z x=>clockRead S p (z 0) x):=by
  apply encOn.sum p.support (fun i z x=>viewPoly S (p.coeff i) x*(z 0)^i)
  intro i _
  exact (encOn.mv (fun j _ x=>x j) (fun j=>encOn.original j) (repPoly S (p.coeff i))).times ((encOn.par 0).power i)
theorem encOn.firstResidual (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](A:Rows k n)
    (P:LaurentRing (Jfield V) k):encOn (bothRows A) (fun z x=>cleared w A P (z 0) x):=by
  let H:=bothRows A
  let S:=addClosure V
  have ch(r:Row k):encOn H (fun _ x=>Complex.exp (lin (rowBlock A r) x)):=by
    have g:=encOn.linear_char A (encOn.covered_old A) r
    have eq(x:Vec n):chi r (monMap A (expo x))=Complex.exp (lin (rowBlock A r) x):=by
      have e:=congrFun (mon_comp (fun _:Fin 1=>r) A (expo_torus x)) 0
      change chi (rowBlock A r) (expo x)=chi r (monMap A (expo x)) at e
      exact e.symm.trans (chi_expo ..)
    simpa only [eq] using g
  apply encOn.sum P.coeff.support (fun r z x=>(clockRead S (Qread w (P.coeff r)).num (z 0) x*∏a∈P.coeff.support.erase r,clockRead S (Qread w (P.coeff a)).den (z 0) x)*Complex.exp (lin (rowBlock A r) x))
  intro r _;apply encOn.times _ (ch r);apply encOn.times (encOn.clockMark S H _) _
  exact encOn.prod _ _ (fun a _=>encOn.clockMark S H _)
theorem first_formats {K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
    (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)
    (ord:RowBudget w A w.a):RowBudget w (bothRows A) w.a ∧
      (∃G,∀t,flatRead (jointPhysical w) (bothRows A) G t=printedPlane w (noneRows n) A f t) ∧
      ∀P:LaurentRing (Jfield V) k,∃Z,∀t,flatRead (jointPhysical w) (bothRows A) Z t=residualPlane w A P t:=by
  refine ⟨both_budget ord,?_,?_⟩
  · have g:=encOn.cut (H:=bothRows A) (A:=noneRows n) (B:=A) (fun i=>Fin.elim0 i) (encOn.covered_old A) f
    obtain ⟨G,rd⟩:=g.flat w;refine ⟨G,?_⟩;intro t;funext p;exact rd t p
  · intro P;obtain ⟨Z,rd⟩:=(encOn.firstResidual w A P).flat w;refine ⟨Z,?_⟩;intro t;funext p;exact rd t p
end EAC.ResultI.Weighted15.Divisor16
end
