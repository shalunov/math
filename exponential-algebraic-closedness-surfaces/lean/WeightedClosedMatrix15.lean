module
public import WeightedTrueMatrixMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
theorem dz_const (i:Fin n) (c:ℂ):dz i (fun _=>c)=0:=by
  funext x;simp [dz,fderiv_const,partialDz,scalarDz]

/-- First-order weak closedness in each antiholomorphic output slot of the
smoothed current, proved on the actual singular threefold. -/
theorem mixed_dz_closed {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 4) (π:Vec n→Vec 3) (cl:CycleClosed S π)
    (j:Fin n) (f H G:Vec n→ℂ) (fs:Smooth f) (hs:Smooth H) (gs:Smooth G) (fc:HasCompactSupport f):
    (∑i,leviAction S π (fun _:Fin 1=>X i) (fun _:Fin 1=>X j) (dz i f) H G)=0:=by
  let F:=fun (c l a k i:Fin n)=>cycleCoeff S π (triBank i k a) (triBank j l c)
    (fun y=>dz i f y*leviCoeff a c H y*leviCoeff k l G y)
  have zero (c l): (∑a,∑k,∑i,F c l a k i)=0:=by
    have eq:=three_ibp false pr up cl (triBank j l c) (fun _=>1) f (db l G) (db c H) contDiff_const fs (db_smooth _ gs) (db_smooth _ hs) fc
    change (∑a,∑k,∑i,cycleCoeff S π (triBank i k a) (triBank j l c) (fun y=>dz i (fun _=>1) y*(f y*leviCoeff a c H y)*leviCoeff k l G y))= -(∑a,∑k,∑i,cycleCoeff S π (triBank i k a) (triBank j l c) (fun y=>1*(dz i f y*leviCoeff a c H y)*leviCoeff k l G y)) at eq
    have dz1 (i:Fin n) (x:Vec n):dz i (fun _=>1) x=0:=congrFun (dz_const i 1) x
    simp only [dz1,zero_mul,cycleCoeff_zero,Finset.sum_const_zero,one_mul] at eq
    exact neg_eq_zero.mp eq.symm
  let E:(Fin n×Fin n)×Slots3 n≃Slots3 n×(Fin n×Fin n):=
    { toFun:=fun ⟨⟨c,l⟩,⟨a,k,i⟩⟩=>((i,l,c),(k,a))
      invFun:=fun ⟨⟨i,l,c⟩,⟨k,a⟩⟩=>((c,l),(a,k,i))
      left_inv:=fun ⟨⟨_,_⟩,⟨_,_,_⟩⟩=>rfl
      right_inv:=fun ⟨⟨_,_,_⟩,⟨_,_⟩⟩=>rfl }
  let U:(Fin n×Fin n)×Slots3 n→ℂ:=fun ⟨⟨c,l⟩,⟨a,k,i⟩⟩=>F c l a k i
  let V:Slots3 n×(Fin n×Fin n)→ℂ:=fun ⟨⟨i,l,c⟩,⟨k,a⟩⟩=>cycleCoeff S π (triBank a k i) (triBank c l j)
        (fun y=>leviCoeff a c H y*dz i f y*leviCoeff k l G y)
  have eq:∑s,U s=∑t,V t:=by
    apply Fintype.sum_equiv E;rintro ⟨⟨c,l⟩,⟨a,k,i⟩⟩
    dsimp [U,V,E,F];rw [triCoeff_both];apply congrArg _;funext y;ring
  have zz:(∑s,U s)=0:=by simp only [Fintype.sum_prod_type,U,zero,Finset.sum_const_zero]
  simpa only [leviAction,Fintype.sum_prod_type,V,triBank] using eq.symm.trans zz

namespace Fan
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
theorem wall_current_dz_closed {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 4) (π:Vec n→Vec 3) (cl:CycleClosed S π)
    (j:Fin n) (f:Vec n→ℂ) (fs:Smooth f) (fc:HasCompactSupport f) (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):
    (∑i,wallCurrent S π (fun _:Fin 1=>X i) (fun _:Fin 1=>X j) (dz i f) A B)=0:=by
  have h (i:Fin n):=wall_current_limit S pr up π cl (fun _:Fin 1=>X i) (fun _:Fin 1=>X j) (dz i f) (dz_smooth _ fs) (compact_dz _ _ fc) A B width width width_pos width_pos width_lim width_lim
  have l:=tendsto_finsetSum Finset.univ (fun i _=>h i)
  simpa only [mixed_dz_closed pr up π cl j f _ _ fs (wall_smooth ..) (wall_smooth ..) fc] using (tendsto_nhds_unique l (tendsto_const_nhds.congr fun m=>(mixed_dz_closed pr up π cl j f _ _ fs (wall_smooth ..) (wall_smooth ..) fc).symm))
end Fan
end EAC.ResultI.Weighted15
end
