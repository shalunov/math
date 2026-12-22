module
public import ECCountOldCoefficientBasis16
public import ECCountClockedContact16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Return14 Normal14 StrictCone Freeze15
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def oldMon (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(u:Row k):OldRing q A:=oldSlot q A (.inr (.inr u))
theorem oldMon_at (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(u:Row k)
    {E:Type}[Field E][Algebra ℂ E](φ:OldRing q A→ₐ[ℂ]E)(nz:∀j,φ (mulRead q A j)≠0):
    φ (oldMon q A u)=toricMon u (fun j=>φ (mulRead q A j)):=old_scale hq hc A (fun _:Fin 1=>u) 0 φ nz
def linearNormal {I R:Type}[Fintype I][CommRing R]{k:ℕ}(b m:I→R)(v:I→Row k)(j:Fin k):R:=
  ∑i,(v i j:R)*(b i*m i)
theorem printed_old_normal (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq hc (noneRows n) A F)
    (pf:Prime F)(kern:∀T,relativeEval hq hc (noneRows n) A T=0↔F∣T):
    let G:=includeCoeffs q (noneRows n) k L.eqn
    let I:=↥G.coeff.support
    let b:I→OldRing q A:=fun i=>addToOld hq A (asBase V (L.eqn.coeff i))
    let m:I→OldRing q A:=fun i=>oldMon q A i
    (∑i,b i*m i)=0 ∧∃j,linearNormal b m Subtype.val j≠0:=by
  intro G I b m
  let φ:OldRing q A→ₐ[ℂ]totalField q:=(slowField q A).val.comp (OldRing q A).val
  have fi:Function.Injective φ:=Subtype.val_injective.comp Subtype.val_injective
  have bc(i:I):φ (b i)=((G.coeff i):totalField q):=base_coeff_generic hq A _
  have mc(i:I):φ (m i)=toricMon (i:Row k) (fun j=>genericMon q (A j)):=by
    apply oldMon_at hq hc A _ _ (fun j=>genericMon_ne hq hc (A j))
  obtain ⟨zero,j,nz⟩:=L.live_sums pf kern
  constructor
  · apply fi;rw [map_sum,map_zero];simpa only [map_mul,bc,mc] using! zero
  · refine ⟨j,fun e=>nz ?_⟩
    have h:=congrArg φ e
    simpa only [linearNormal,map_sum,map_intCast,map_mul,bc,mc,map_zero,torusSlope] using h
end EAC.ResultI.Weighted15.Block16
end
