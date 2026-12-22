module
public import StrictClosedBankParts16
public import StrictOrdinaryBiClosed16
public import WeightedAbsIdentity15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15
variable {n:ℕ}
def fourHessian (S:Set (Vec n))(π:Vec n→Vec 3)(F:FourField n)(f g:Vec n→ℂ):ℂ:=
  ∑t:Slots3 n,∑s:Slots3 n,cycleCoeff S π (triBank s.2.2 s.2.1 s.1) (triBank t.2.2 t.2.1 t.1)
    (fun y=>leviCoeff s.2.2 t.2.2 g y*f y*F s.2.1 s.1 t.2.1 t.1 y)
/-- ddᶜ interchanges its two scalar arguments on the actual threefold for the
balanced ordinary four-form; unlike the two-wall case F need not split. -/
theorem four_parts {S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 4)
    {π:Vec n→Vec 3}(cl:CycleClosed S π){F:FourField n}(bc:BiClosed F)
    (f g:Vec n→ℂ)(fs:Smooth f)(gs:Smooth g)(fc:HasCompactSupport f):
    fourHessian S π F f g=fourHessian S π F g f:=by
  let M:=fun (s t:Slots3 n)=>cycleCoeff S π (triBank s.2.2 s.2.1 s.1) (triBank t.2.2 t.2.1 t.1)
  let T:=fun (h v:Vec n→ℂ) (s t:Slots3 n)=>M s t (fun y=>leviCoeff s.2.2 t.2.2 v y*h y*F s.2.1 s.1 t.2.1 t.1 y)
  let B:=fun (s t:Slots3 n)=>M s t (fun y=>db t.2.2 g y*dz s.2.2 f y*F s.2.1 s.1 t.2.1 t.1 y)
  have hol (t:Slots3 n):(∑s,T f g s t)= -(∑s,B s t):=by
    have eq:=bank_parts false pr up cl (triBank t.2.2 t.2.1 t.1)
      (fun k a=>F k a t.2.1 t.1) (fun k a=>bc.1 ..) (fun i k a y=>bc.2.1 i k a t.2.1 t.1 y)
      (db t.2.2 g) f (db_smooth _ gs) fs (.inr fc)
    simp only [Fintype.sum_prod_type];exact eq
  have anti (s:Slots3 n):(∑t,B s t)= -(∑t,T g f s t):=by
    have eq:=bank_parts true pr up cl (triBank s.2.2 s.2.1 s.1)
      (fun k a=>F s.2.1 s.1 k a) (fun k a=>bc.1 ..) (fun i k a y=>bc.2.2 i k a s.2.1 s.1 y)
      g (dz s.2.2 f) gs (dz_smooth _ fs) (.inr (compact_dz _ _ fc))
    simp only [derivSlot,cycleSlot,ite_true,↓reduceIte] at eq
    simp only [←dzdb_comm _ _ fs] at eq
    let b:=fun t:Slots3 n=>M s t (fun y=>g y*leviCoeff s.2.2 t.2.2 f y*F s.2.1 s.1 t.2.1 t.1 y)
    have ex:(∑t,B s t)= -(∑t,b t):=by simp only [Fintype.sum_prod_type];exact eq
    rw [ex];congr 1;apply Finset.sum_congr rfl;intro t _;apply congrArg (M s t);funext y;ring
  change (∑t,∑s,T f g s t)=∑t,∑s,T g f s t
  calc _= -(∑t,∑s,B s t):=by simp_rw [hol];rw [Finset.sum_neg_distrib]
       _= -(∑s,∑t,B s t):=by rw [Finset.sum_comm]
       _=∑s,∑t,T g f s t:=by simp_rw [anti];simp only [Finset.sum_neg_distrib,neg_neg]
       _=_:=Finset.sum_comm
end EAC.ResultI.StrictCone.Newton16
end
