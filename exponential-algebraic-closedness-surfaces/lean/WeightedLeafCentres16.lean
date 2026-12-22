module
public import WeightedLeafFunctionField16
public import WeightedLeafOldDegree16
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem row_basic (A:Rows k n)(r:Row n):rowSlot q A r=∑j,(r j:OldRing q A)*baseX q A j:=by
  apply Subtype.ext
  change _=(OldRing q A).val (∑j,(r j:OldRing q A)*baseX q A j)
  rw [map_sum];simp only [map_mul,map_intCast];rfl
theorem point_of_place (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(sat:Sat A)(τ:OldRing q A→ₐ[ℂ]ℂ)
    (nz:∀i,τ (mulRead q A i)≠0):
    ∃p:Point n,∀j,τ (oldSlot q A j)=signals p (labels A j):=by
  obtain ⟨T,inv⟩:=sat
  let x i:=τ (baseX q A i)
  let y i:=τ (mulRead q A i)
  let p:Point n:=(x,monMap T y)
  have back:monMap A p.2=y:=by change monMap A (monMap T y)=y;rw [←mon_comp _ _ nz,inv,mon_one]
  refine ⟨p,?_⟩
  rintro ((i|i)|r|b)
  · rfl
  · exact (congrFun back i).symm
  · change τ (rowSlot q A r)=lin r x
    rw [row_basic,map_sum];simp only [map_mul,map_intCast];rfl
  · let B:Rows 1 k:=fun _=>b
    have s:=old_scale hq hc A B 0 τ nz
    change τ (oldPair q A B (.inr 0))=monMap (B*A) p.2 0
    rw [mon_comp B A (mon_torus T nz),back];exact s
theorem tuple_move_of_move (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(φ:OldRing q A→ₐ[ℂ]Mero.M)
    (nz:∀i,φ (mulRead q A i)≠0)(mv:∃a,Mero.D (φ a)≠0):
    ∃i,Mero.D (φ (oldBase q A i))≠0:=by
  classical
  by_contra! zero
  let C:Subalgebra ℂ Mero.M:=(Algebra.ofId ℂ Mero.M).range
  have c(j:Fin n⊕Fin k):φ (oldSlot q A (.inl j))∈C:=by
    have eq:=zero (finSumFinEquiv j)
    change Mero.D (φ (oldSlot q A (.inl (finSumFinEquiv.symm (finSumFinEquiv j)))))=0 at eq
    rw [Equiv.symm_apply_apply] at eq
    obtain ⟨v,ev⟩:=(Mero.constants_exact _).mp eq;exact ⟨v,ev.symm⟩
  have allj(j:Slots n k):φ (oldSlot q A j)∈C:=by
    rcases j with w|r|b
    · exact c w
    · change φ (rowSlot q A r)∈C;rw [row_basic,map_sum]
      exact C.sum_mem (fun j _=>by rw [map_mul,map_intCast];exact C.mul_mem (C.intCast_mem _) (c (.inl j)))
    · let B:Rows 1 k:=fun _=>b
      change φ (oldPair q A B (.inr 0))∈C;rw [old_scale hq hc A B 0 φ nz]
      apply C.prod_mem;intro i _
      obtain ⟨v,ev⟩:=c (.inr i)
      exact ⟨v^(B 0 i),by rw [map_zpow₀];exact congrArg (fun z:Mero.M=>z^(B 0 i)) ev⟩
  have le:⊤≤C.comap φ:=by rw [←oldSlot_generates (q:=q) A];exact Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩;exact allj i)
  obtain ⟨a,an⟩:=mv
  obtain ⟨v,ev⟩:=le (show a∈(⊤:Subalgebra ℂ (OldRing q A)) from trivial)
  exact an ((Mero.constants_exact _).mpr ⟨v,ev.symm⟩)
end EAC.ResultI.Weighted15.Leaf16
end
