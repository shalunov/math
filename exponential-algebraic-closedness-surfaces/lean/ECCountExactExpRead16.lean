module
public import ECCountTruePrincipalMinor16
public import ECCountExponentialSlope16
public import StrictPrintedMark16
public import ECCountPhysicalEtale16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Return14 Normal14 StrictCone Freeze15 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem included_support (A:Rows k n)(f:LaurentOver (baseRing q A) n):
    (includeCoeffs q A n f).coeff.support=f.coeff.support:=by
  ext i;simp only [Finsupp.mem_support_iff,includeCoeffs,coeff_mapRingHom]
  apply not_congr;constructor
  · intro h;exact Subtype.ext (congrArg (fun b:slowField q A=>b.val) h)
  · intro h;rw [h,map_zero]
theorem cut_exp_read (A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(x:Vec n)(hx:x∈addClosure V):
    physicalCut (noneRows n) A f (graph x)=expRead (fun i:slowIndex A f=>(i:Row k))
      (fun i=>atPoint _ x hx (slowInputs V A f (.inl i))) (fun j=>atPoint _ x hx (slowInputs V A f (.inr j))):=by
  classical
  unfold expRead physicalCut
  simp only [slowInputs,Sum.elim_inl,Sum.elim_inr,base_coeff_physical,row_physical]
  let val (i:Row k):ℂ:=MvPolynomial.eval (EAC.joint (noneRows n) (graph x)) (slotPoly (noneRows n) (f.coeff i))*Complex.exp (lin i (addMap A x))
  change _=∑i:↥(includeCoeffs q (noneRows n) k f).coeff.support,val i.val
  rw [Finset.sum_coe_sort]
  have eq:(includeCoeffs q (noneRows n) k f).coeff.support=f.coeff.support:=by
    ext i;simp only [Finsupp.mem_support_iff,includeCoeffs,coeff_mapRingHom]
    apply not_congr;constructor
    · intro h;exact Subtype.ext (congrArg (fun b:slowField q (noneRows n)=>b.val) h)
    · intro h;rw [h,map_zero]
  rw [eq];apply Finset.sum_congr rfl;intro i _
  dsimp only [val];congr 1
  change chi i (monMap A (expo x))=Complex.exp (lin i (addMap A x))
  have tor:monMap A (expo x)=expo (addMap A x):=congrArg Prod.snd (graph_map A x)
  rw [tor,chi_expo]
theorem slow_view_read (A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(x:Vec n)(hx:x∈addClosure V):
    physicalCut (noneRows n) A f (graph x)=expRead (fun i:slowIndex A f=>(i:Row k))
      (fun i=>viewPoly _ (slowInputs V A f (.inl i)) x) (fun j=>viewPoly _ (slowInputs V A f (.inr j)) x):=by
  simpa only [view_at _ _ hx] using cut_exp_read A f x hx
end EAC.ResultI.Weighted15.Block16
end
