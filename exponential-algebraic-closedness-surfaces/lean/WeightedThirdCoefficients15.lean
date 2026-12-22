module
public import WeightedThirdLevi15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n:ℕ}

theorem triCoeff_both (S:Set (Vec n)) (π:Vec n→Vec 3) (i k a j l c:Fin n) (f:Vec n→ℂ):
    cycleCoeff S π (triBank i k a) (triBank j l c) f=cycleCoeff S π (triBank a k i) (triBank c l j) f:=by
  have x:=triCoeff_flip S π (triBank c l j) i k a f
  have y:=triSlot_flip true S π (triBank i k a) j l c f
  change cycleCoeff S π (triBank i k a) (triBank c l j) f= -cycleCoeff S π (triBank i k a) (triBank j l c) f at y
  rw [x,y,neg_neg]

/-- Coordinates of the actual distributional complex Hessian of a mixed
current, including off-diagonal residual rows. -/
theorem triAction_coeff (S:Set (Vec n)) (π:Vec n→Vec 3) (f F H G:Vec n→ℂ):
    triAction S π f F H G=∑j,∑i,leviAction S π (fun _:Fin 1=>X i) (fun _:Fin 1=>X j) (fun y=>f y*leviCoeff i j F y) H G:=by
  let E:Slots3 n×Slots3 n≃Slots3 n×Slots3 n:=
    { toFun:=fun ⟨⟨c,l,j⟩,⟨a,k,i⟩⟩=>((j,i,l),(c,k,a))
      invFun:=fun ⟨⟨j,i,l⟩,⟨c,k,a⟩⟩=>((c,l,j),(a,k,i))
      left_inv:=fun ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩=>rfl
      right_inv:=fun ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩=>rfl }
  let left:Slots3 n×Slots3 n→ℂ:=fun ⟨⟨c,l,j⟩,⟨a,k,i⟩⟩=>cycleCoeff S π (triBank i k a) (triBank j l c)
    (fun y=>leviCoeff i j F y*(f y*leviCoeff a c H y)*leviCoeff k l G y)
  let right:Slots3 n×Slots3 n→ℂ:=fun ⟨⟨j,i,l⟩,⟨c,k,a⟩⟩=>cycleCoeff S π (triBank a k i) (triBank c l j)
    (fun y=>leviCoeff a c H y*(f y*leviCoeff i j F y)*leviCoeff k l G y)
  have eq:∑s,left s=∑t,right t:=by
    apply Fintype.sum_equiv E;rintro ⟨⟨c,l,j⟩,⟨a,k,i⟩⟩
    dsimp [left,right,E];rw [triCoeff_both];apply congrArg _;funext y;ring
  simpa only [Fintype.sum_prod_type,left,right,triAction,leviAction,triBank] using eq
end EAC.ResultI.Weighted15
end
