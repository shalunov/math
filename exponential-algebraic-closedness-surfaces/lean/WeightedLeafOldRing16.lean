module
public import WeightedLeafFiberGuard16
public import WeightedNestedOriginal16
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative
variable {n k m:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
abbrev Slots(n k:ℕ):=(Fin n⊕Fin k)⊕(Row n⊕Row k)
def rowProd (b:Row k)(A:Rows k n):Row n:=fun j=>∑i,b i*A i j
def labels (A:Rows k n):Slots n k→Signals n:=
  Sum.elim (Sum.elim (fun i=>raw (.inl i)) (fun j=>character (A j)))
    (Sum.elim row (fun b=>character (rowProd b A)))
def reads (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n):Slots n k→slowField q A:=
  Sum.elim (slowValue q A) (Sum.elim (fun r=>∑i,(r i:slowField q A)*slowValue q A (.inl i))
                                  (fun b=>∏j,(slowValue q A (.inr j))^(b j)))
def oldFieldIn (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n):slowField q A→ₐ[ℂ]K:=
  (totalField q).val.comp (slowField q A).val
theorem read_exact (hc:ClosedG V)(hq:Generic V q)(A:Rows k n)(j:Slots n k):
    oldFieldIn q A (reads q A j)=values q (labels A j):=by
  rcases j with i|b
  · cases i with |inl j=>rfl |inr j=>exact genericMon_val hq hc _
  · rcases b with r|b
    · change oldFieldIn q A (∑i,(r i:slowField q A)*slowValue q A (.inl i))=q (fun p=>lin r p.1)
      have e:(fun p:Point n=>lin r p.1)=∑j,algebraMap ℂ (Point n→ℂ) (r j)*(fun p=>p.1 j):=by
        funext p;rw [Finset.sum_apply];rfl
      rw [e,map_sum,map_sum]
      refine Finset.sum_congr rfl (fun i _=>?_)
      rw [map_mul,map_mul,AlgHom.commutes,map_intCast,map_intCast];rfl
    · change oldFieldIn q A (∏j,(slowValue q A (.inr j))^(b j))=q (fun p=>chi (rowProd b A) p.2)
      rw [←genericMon_val hq hc]
      let N:Rows 1 k:=fun _=>b
      have e:genericMon q (rowProd b A)=∏i,(genericMon q (A i))^(b i):=genericMon_comp hq hc A N 0
      change _=((totalField q).val (genericMon q (rowProd b A)))
      rw [e,map_prod,map_prod]
      exact Finset.prod_congr rfl (fun i _=>by rw [map_zpow₀,map_zpow₀];rfl)
abbrev OldRing (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n):=Algebra.adjoin ℂ (range (reads q A))
def oldSlot (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(i:Slots n k):OldRing q A:=
  ⟨reads q A i,Algebra.subset_adjoin (mem_range_self _)⟩
def oldIndices (A:Rows k n)(B:Rows m k):Coord m→Slots n k:=
  Sum.elim (fun j=>.inr (.inl ((B*A) j))) (fun j=>.inr (.inr (B j)))
theorem old_pair_exact (A:Rows k n)(B:Rows m k)(p:Point n)(j:Coord m):
    signals p (labels A (oldIndices A B j))=coords (pairMap (B*A) p) j:=by cases j <;> rfl
end EAC.ResultI.Weighted15.Leaf16
end
