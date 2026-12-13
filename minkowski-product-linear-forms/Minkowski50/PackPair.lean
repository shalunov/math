module

public import Minkowski50.FrameGram
public import Minkowski50.PackDef

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

/-- We need no primitive basis on either side: splitting the first frame along its
intersection with the second already gives the product inequality. -/
theorem submod {A : Mat n} (ha : A.det ≠ 0) (p q : Pack n) (hn : ¬ Over q.X p.X) :
    ∃ u v : Pack n, u.k < p.k ∧ u.k + v.k = p.k + q.k ∧
      gram A u * gram A v ≤ gram A p * gram A q := by
  obtain ⟨B,T,ho,hh,ht⟩ := adapt p.X q.X p.z q.z q.full hn
  let U := p.X*first T (bmat B)
  let V := p.X*last T (bmat B)
  have hu : Full U := by
    apply Full.head (Y:=V)
    rw [full_pos,rebasis_eq]
    exact (full_pos _).mp p.full
  have hz : Z U := p.z.mul ((bmat_z B).cut _ _)
  have hz' : Z V := p.z.mul ((bmat_z B).cut _ _)
  obtain ⟨u,hu',hgu⟩ := convert_frame A U hz hu
  obtain ⟨v,hv',hgv⟩ := convert_frame A (q.X.fromCols V) (q.z.join hz') hh
  refine ⟨u,v,?_,?_,?_⟩
  · simpa [hu'] using ht
  · have hs := head_plus_tail T
    rw [hu',hv',Fintype.card_sum,Fintype.card_fin]
    rw [Fintype.card_fin] at hs
    omega
  · rw [hgu,hgv,Matrix.mul_fromCols]
    have he : vol ((A*U).fromCols (A*V)) = gram A p := by
      unfold U V gram
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rebasis_eq]
    exact (gram_pair (A*V) (((full_sq _).mpr ha).mul q.full)
      (((full_sq _).mpr ha).mul hu) (ho.left A)).trans (by rw [he];exact le_rfl)

end Inhomogeneous.Frame
end
