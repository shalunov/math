module
public import OrdinaryIntegratedGram16
public import StrictFourExactSlice16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan Ordinary16 Toric16.General16 Normal14
variable {p n d e:ℕ} {W:Set (Point n)} {L:Layout W d}
def fourEntry (S:Set (Vec p))(π:Vec p→Vec 3)(F:FourField p)(i j:Fin p)(f:Vec p→ℂ):ℂ:=
  ∑b,∑l,∑a,∑k,cycleCoeff S π (triBank i k a) (triBank j l b) (fun y=>f y*F k a l b y)
theorem fourEntry_closed {S:Set (Vec p)}(pr:ClosedPrime S)(up:¬AtLeast S id 4){π:Vec p→Vec 3}
    (cl:CycleClosed S π){F:FourField p}(bc:BiClosed F)(j:Fin p)(f:Vec p→ℂ)(fs:Smooth f)(fc:HasCompactSupport f):
    (∑i,fourEntry S π F i j (dz i f))=0:=by
  let T:=fun i b l a k=>cycleCoeff S π (triBank i k a) (triBank j l b) (fun y=>dz i f y*F k a l b y)
  have z(b l:Fin p):(∑a,∑k,∑i,T i b l a k)=0:=
    closed_slot false pr up cl (triBank j l b) (fun k a=>F k a l b) (fun k a=>bc.1 ..)
      (fun i k a y=>bc.2.1 i k a l b y) f fs fc
  change (∑i,∑b,∑l,∑a,∑k,T i b l a k)=0
  rw [Finset.sum_comm];apply Finset.sum_eq_zero;intro b _
  rw [Finset.sum_comm];apply Finset.sum_eq_zero;intro l _
  rw [←z b l,Finset.sum_comm];apply Finset.sum_congr rfl;intro a _;exact Finset.sum_comm
theorem fourEntry_hessian (S:Set (Vec p))(π:Vec p→Vec 3)(F:FourField p)(f g:Vec p→ℂ):
    fourHessian S π F f g=∑j,∑i,fourEntry S π F i j (fun y=>leviCoeff i j g y*f y):=by
  let perm:Slots3 p×Slots3 p≃Slots3 p×Slots3 p:=
   {toFun:=fun ⟨⟨b,l,j⟩,⟨a,k,i⟩⟩=>((j,i,b),(l,a,k))
    invFun:=fun ⟨⟨j,i,b⟩,⟨l,a,k⟩⟩=>((b,l,j),(a,k,i))
    left_inv:=fun ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩=>rfl
    right_inv:=fun ⟨⟨_,_,_⟩,⟨_,_,_⟩⟩=>rfl}
  let term:=fun (j i b l a k:Fin p)=>cycleCoeff S π (triBank i k a) (triBank j l b) (fun y=>leviCoeff i j g y*f y*F k a l b y)
  let right:Slots3 p×Slots3 p→ℂ:=fun ⟨⟨j,i,b⟩,⟨l,a,k⟩⟩=>term j i b l a k
  have eq:=Equiv.sum_comp perm right
  simpa only [fourHessian,fourEntry,Fintype.sum_prod_type,perm,right,term,Equiv.coe_fn_mk] using eq
end EAC.ResultI.StrictCone.Newton16
end
