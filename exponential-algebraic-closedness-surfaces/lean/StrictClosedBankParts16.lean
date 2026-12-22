module
public import OrdinaryGraphStokes16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Toric16.General16
variable {n:ℕ}
/-- Product integration by parts against a closed coefficient block on the
actual threefold; the smooth coefficient is not required to be an exact Levi form. -/
theorem bank_parts (t:Bool){S:Set (Vec n)}(pr:ClosedPrime S)(up:¬AtLeast S id 4)
    {π:Vec n→Vec 3}(cl:CycleClosed S π)(q:Fin 3→Normal14.BP n)
    (F:Fin n→Fin n→Vec n→ℂ)(sm:∀k a,Smooth (F k a))
    (closed:∀i k a y,derivSlot t i (F k a) y+derivSlot t k (F a i) y+derivSlot t a (F i k) y=0)
    (f g:Vec n→ℂ)(fs:Smooth f)(gs:Smooth g)(fc:HasCompactSupport f ∨ HasCompactSupport g):
    (∑a,∑k,∑i,cycleSlot t S π (fun _:Fin 1=>X a) q i k
      (fun y=>derivSlot t i f y*g y*F k a y))=
    -(∑a,∑k,∑i,cycleSlot t S π (fun _:Fin 1=>X a) q i k
      (fun y=>f y*derivSlot t i g y*F k a y)):=by
  have supp:HasCompactSupport (fun y=>f y*g y):=fc.elim (fun h=>h.mul_right) (fun h=>h.mul_left)
  have z:=closed_slot t pr up cl q F sm closed _ (fs.mul gs) supp
  let L:=fun (a k i:Fin n)=>cycleSlot t S π (fun _:Fin 1=>X a) q i k
  have add (a k i):L a k i (fun y=>derivSlot t i (fun x=>f x*g x) y*F k a y)=
      L a k i (fun y=>derivSlot t i f y*g y*F k a y)+L a k i (fun y=>f y*derivSlot t i g y*F k a y):=by
    rw [derivSlot_mul t i fs gs];simp_rw [add_mul]
    apply cycleSlot_add t S pr up
    · exact ((derivSlot_smooth t i fs).mul gs).mul (sm k a)
    · exact (fs.mul (derivSlot_smooth t i gs)).mul (sm k a)
    · apply HasCompactSupport.mul_right
      exact fc.elim (fun h=>(derivSlot_compact t i h).mul_right) (fun h=>h.mul_left)
    · apply HasCompactSupport.mul_right
      exact fc.elim (fun h=>h.mul_right) (fun h=>(derivSlot_compact t i h).mul_left)
  apply eq_neg_of_add_eq_zero_left
  change (∑a,∑k,∑i,L a k i _)=0 at z
  simpa only [add,Finset.sum_add_distrib] using z
end EAC.ResultI.StrictCone.Newton16
end
