module
public import WeightedHilbertBank16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
structure PairBank (G R:LaurentRing K b)(M:ℕ) where
  h:ℕ
  H:Fin h→LaurentRing K b
  A:Fin h→LaurentRing K b
  B:Fin h→LaurentRing K b
  ind:LinearIndependent K H
  pair:∀i,A i*G+B i*R=H i
  supp:∀i,(H i).coeff.support⊆natBox b M

theorem cube_pair_bank (G R:LaurentRing K b)(gi:Irreducible G)(nd:¬G∣R):
    ∃c:ℕ,∀M:ℕ,∃k:PairBank G R M,
      k.h≤(M+1)^b ∧ ((M+1)^b-k.h)*(M+1)^2≤c*(M+1)^b:=by
  classical
  let I:=Ideal.span ({G,R}:Set (LaurentRing K b))
  have gi':G∈I:=Ideal.subset_span (by simp)
  have ri':R∈I:=Ideal.subset_span (by simp)
  obtain ⟨c,bd⟩:=hilbert_box I (b-2) (fun m z h=>by have:=bad_codimension_two G R gi nd I gi' ri' z h;omega)
  refine ⟨c,fun M=>?_⟩
  obtain ⟨h,H,dim,ind,ss⟩:=ideal_basis I (natBox b M)
  have prs (i):∃A B,A*G+B*R=H i:=Ideal.mem_span_pair.mp (ss i).1
  choose A B hab using prs
  refine ⟨⟨h,H,A,B,ind,hab,fun i=>(ss i).2⟩,?_,?_⟩
  · change h≤(M+1)^b;rw [card_natBox] at dim;omega
  · change ((M+1)^b-h)*(M+1)^2≤_
    rw [card_natBox] at dim
    rw [show (M+1)^b-h=Module.finrank K (boxSpace I (natBox b M)) by omega]
    by_cases bb:2≤b
    · calc _ ≤ (c*(M+1)^(b-2))*(M+1)^2:=Nat.mul_le_mul_right _ (bd M)
           _ = _ := by rw [mul_assoc,←pow_add,Nat.sub_add_cancel bb]
    · cases subsingleton_or_nontrivial (LaurentRing K b ⧸ I) with
      | inl hh=>have :Module.finrank K (boxSpace I (natBox b M))=0:=Module.finrank_zero_of_subsingleton
                simp [this]
      | inr hh=>
        have h:=bad_codimension_two G R gi nd I gi' ri' (Fin.elim0 :Fin 0→_) (algebraicIndependent_empty_type_iff.mpr (algebraMap K _).injective)
        omega
end EAC.ResultI.Weighted15.Wronskian16
end
