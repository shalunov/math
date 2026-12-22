module
public import WeightedLeafReadouts16
@[expose] public section
noncomputable section
open Set Algebra
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative
variable {n k:ℕ} {K:Type}[Field K][Algebra ℂ K] {q:(Point n→ℂ)→ₐ[ℂ]K}
def augmented (A:Rows k n):((Fin n⊕Fin k)⊕Fin k)→slowField q A:=
  Sum.elim (slowValue q A) (fun i=>(slowValue q A (.inr i))⁻¹)
theorem old_presentation (A:Rows k n):
    OldRing q A=Algebra.adjoin ℂ (range (augmented (q:=q) A)):=by
  classical
  let T:=Algebra.adjoin ℂ (range (augmented (q:=q) A))
  have direct(i:Fin n⊕Fin k):slowValue q A i∈T:=Algebra.subset_adjoin ⟨Sum.inl i,rfl⟩
  have inverse(i:Fin k):(slowValue q A (.inr i))⁻¹∈T:=Algebra.subset_adjoin ⟨Sum.inr i,rfl⟩
  apply le_antisymm
  · apply Algebra.adjoin_le;rintro _ ⟨j,rfl⟩
    rcases j with i|a
    · exact direct i
    · rcases a with a|b
      · change (∑i,(a i:slowField q A)*slowValue q A (.inl i))∈T
        exact T.sum_mem (fun j _=>T.mul_mem (T.intCast_mem _) (direct (.inl j)))
      · change (∏i,(slowValue q A (.inr i))^(b i))∈T
        apply T.prod_mem
        intro j _;cases h:b j with
        | ofNat t=>rw [Int.ofNat_eq_natCast,zpow_natCast];exact T.pow_mem (direct (.inr j)) t
        | negSucc t=>rw [zpow_negSucc,←inv_pow];exact T.pow_mem (inverse j) _
  · apply Algebra.adjoin_le;rintro _ ⟨j,rfl⟩
    cases j with
    | inl i=>exact Algebra.subset_adjoin ⟨Sum.inl i,rfl⟩
    | inr i=>
      let b:Row k:=Pi.single i (-1)
      have v:reads q A (.inr (.inr b))=(slowValue q A (.inr i))⁻¹:=by
        simp [reads,b,Pi.single_apply]
      change (slowValue q A (.inr i))⁻¹∈OldRing q A
      rw [←v]
      exact Algebra.subset_adjoin (mem_range_self _)
theorem finite_old (A:Rows k n):Algebra.FiniteType ℂ (OldRing q A):=by
  rw [old_presentation];exact Algebra.FiniteType.adjoin_of_finite (finite_range _)
end EAC.ResultI.Weighted15.Leaf16
end
