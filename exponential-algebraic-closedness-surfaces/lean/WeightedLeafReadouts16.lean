module
public import WeightedLeafPaired16
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative
variable {n k m:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
def addRead (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(i:Fin k):OldRing q A:=oldSlot q A (.inr (.inl (A i)))
def mulRead (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(i:Fin k):OldRing q A:=oldSlot q A (.inl (.inr i))
def baseX (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(i:Fin n):OldRing q A:=oldSlot q A (.inl (.inl i))
theorem add_from_base (A:Rows k n)(i:Fin k):addRead q A i=∑j,(A i j:OldRing q A)*baseX q A j:=by
  apply Subtype.ext
  change _=(OldRing q A).val (∑j,(A i j:OldRing q A)*baseX q A j)
  rw [map_sum];simp only [map_mul,map_intCast];rfl
theorem add_pair (A:Rows k n)(B:Rows m k)(i:Fin m):
    oldPair q A B (.inl i)=∑j,(B i j:OldRing q A)*addRead q A j:=by
  apply Subtype.ext
  change (∑l,((B*A) i l:slowField q A)*slowValue q A (.inl l))=(OldRing q A).val (∑j,(B i j:OldRing q A)*addRead q A j)
  rw [map_sum];simp only [map_mul,map_intCast,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm];exact Finset.sum_congr rfl (fun j _=>by change _=(B i j:slowField q A)*(∑l:Fin n,(A j l:slowField q A)*slowValue q A (.inl l));rw [Finset.mul_sum];simp only [mul_assoc])
theorem clear_int {L:Type}[Field L] {v:L}(nz:v≠0)(b:ℤ):
    v^b*v^(-b).toNat=v^b.toNat:=by
  cases b with
  | ofNat a=>simp
  | negSucc a=>simpa [zpow_negSucc, pow_succ] using inv_mul_cancel₀ (pow_ne_zero (a+1) nz)

theorem old_scale (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(B:Rows m k)(i:Fin m)
    {L:Type}[Field L][Algebra ℂ L](φ:OldRing q A→ₐ[ℂ]L)(hy:∀j,φ (mulRead q A j)≠0):
    φ (oldPair q A B (.inr i))=∏j,(φ (mulRead q A j))^(B i j):=by
  let y(j):=mulRead q A j
  let F:=slowField q A
  have nz(j):((OldRing q A).val (y j):F)≠0:=fun e=>genericMon_ne hq hc (A j) (congrArg Subtype.val e)
  have rep:oldPair q A B (.inr i)*(∏j,(y j)^(-(B i j)).toNat)=∏j,(y j)^(B i j).toNat:=by
    apply Subtype.ext
    change (OldRing q A).val (_*_)= (OldRing q A).val _
    rw [map_mul,map_prod,map_prod]
    simp only [map_pow]
    change (∏j,((OldRing q A).val (y j))^(B i j))*_ = _
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl;intro j _;exact clear_int (nz j) _
  have h:=congrArg φ rep
  simp only [map_mul,map_prod,map_pow] at h
  apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun j _=>pow_ne_zero (-(B i j)).toNat (hy j)))
  rw [h,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _=>(clear_int (hy j) _).symm)
end EAC.ResultI.Weighted15.Leaf16
end
