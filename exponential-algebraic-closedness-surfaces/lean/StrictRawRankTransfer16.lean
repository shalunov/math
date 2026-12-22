module
public import StrictNestedRecords16
public import ProjectiveAdaptedRank15
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

open Pivot15.Gauss Algebra
variable {F:Type} [Field F] [Algebra ℂ F]
theorem raw_rank_transfer (U H:Rows n n)(inv:H*U=1)(slow:Set (Fin n))(e:Fin m↪Fin n)(g:Fin r↪Fin n)
    (eg:range g=slowᶜ)(p z:Fin n→F)(b:Fin m→F)(core:z∘e=b)
    (van:∀i∈slow,linearRows U p i=0)(rows:∀i∉slow,linearRows U p i=z i)
    (hit:∃j,p j≠0)(rank:(2:Cardinal)≤trdeg ℂ (adjoin ℂ (range b ∪ range p))):
    (∃i,z (g i)≠0) ∧ (2:Cardinal)≤trdeg ℂ (adjoin ℂ (range (z∘e) ∪ range (z∘g))):=by
  let T:=adjoin ℂ (range (z∘e) ∪ range (z∘g))
  have row (j):linearRows U p j∈T:=by
    by_cases h:j∈slow
    · rw [van j h];exact T.zero_mem
    · obtain ⟨i,rfl⟩:=show j∈range g from eg.symm ▸ h
      rw [rows _ h];exact Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)
  have back (i):p i∈T:=by
    rw [←congrFun (linear_inverse U H inv p) i]
    change (∑j,(H i j:F)*linearRows U p j)∈T
    exact T.sum_mem (fun j _=>T.mul_mem (T.intCast_mem _) (row j))
  constructor
  · by_contra! hn
    have all:linearRows U p=0:=by
      funext j;by_cases h:j∈slow
      · exact van j h
      · obtain ⟨i,rfl⟩:=show j∈range g from eg.symm ▸ h;exact (rows _ h).trans (hn i)
    obtain ⟨j,ne⟩:=hit;apply ne
    rw [←congrFun (linear_inverse U H inv p) j,all]
    change (∑i,(H j i:F)*0)=0;simp
  · have le:adjoin ℂ (range b ∪ range p)≤T:=by
      apply Algebra.adjoin_le;rintro y (⟨i,rfl⟩|⟨i,rfl⟩)
      · rw [←core];exact Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩)
      · exact back i
    exact rank.trans (trdeg_le_of_injective (Subalgebra.inclusion le) (Subalgebra.inclusion_injective le))
end EAC.ResultI.Weighted15.Block16
end
