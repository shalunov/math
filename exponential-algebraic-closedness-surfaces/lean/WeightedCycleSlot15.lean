module
public import WeightedWirtingerJet15
public import WeightedCycleSigns15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {e n r:ℕ}
abbrev Smooth (f:Vec n→ℂ):Prop:=ContDiff ℝ ∞ f
def derivSlot (t:Bool) (i:Fin n) (f:Vec n→ℂ):Vec n→ℂ:=if t then db i f else dz i f
theorem derivSlot_smooth (t:Bool) (i:Fin n) {f:Vec n→ℂ} (hf:Smooth f):Smooth (derivSlot t i f):=by
  cases t <;>simp only [derivSlot,if_true,if_false,Bool.false_eq_true] <;>first|exact dz_smooth _ hf|exact db_smooth _ hf
theorem derivSlot_compact (t:Bool) (i:Fin n) {f:Vec n→ℂ} (hf:HasCompactSupport f):HasCompactSupport (derivSlot t i f):=by
  cases t
  · exact compact_dz i f hf
  · exact (compact_dz i _ (hf.comp_left (map_zero (starRingEnd ℂ)))).comp_left (map_zero (starRingEnd ℂ))
theorem derivSlot_comm (t s:Bool) (i j:Fin n) {f:Vec n→ℂ} (hf:Smooth f):
    derivSlot t i (derivSlot s j f)=derivSlot s j (derivSlot t i f):=by
  cases t <;>cases s
  · exact dzdz_comm _ _ hf
  · exact dzdb_comm _ _ hf
  · exact (dzdb_comm _ _ hf).symm
  · exact dbdb_comm _ _ hf
theorem derivSlot_mul (t:Bool) (i:Fin n) {f h:Vec n→ℂ} (hf:Smooth f) (hh:Smooth h):
    derivSlot t i (fun x=>f x*h x)=fun x=>derivSlot t i f x*h x+f x*derivSlot t i h x:=by
  have z (f h:Vec n→ℂ) (hf:Smooth f) (hh:Smooth h) (x:Vec n):dz i (fun x=>f x*h x) x=dz i f x*h x+f x*dz i h x:=by
    rw [dz_eq,dz_eq,dz_eq];apply StrictCone.dZ_mul _ (hf.differentiable (by simp) _) (hh.differentiable (by simp) _)
  cases t
  · exact funext (z _ _ hf hh)
  · funext x;change conj (dz i (fun y=>conj (f y*h y)) x)=_
    simp only [map_mul]
    rw [z (fun y=>conj (f y)) (fun y=>conj (h y)) (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hf) (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hh)]
    simp only [map_add,map_mul,Complex.conj_conj];rfl

def cycleSlot (t:Bool) (S:Set (Vec n)) (π:Vec n→Vec ((r+1)+1)) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin ((r+1)+1)→MvPolynomial (Fin n) ℂ)
    (i k:Fin n) (f:Vec n→ℂ):ℂ:=if t then cycleCoeff S π q (doubleBank i k p) f else cycleCoeff S π (doubleBank i k p) q f

theorem cycleSlot_alt (t:Bool) (S:Set (Vec n)) (π:Vec n→Vec ((r+1)+1)) (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin ((r+1)+1)→MvPolynomial (Fin n) ℂ)
    (i k:Fin n) (f:Vec n→ℂ):cycleSlot t S π p q k i f= -cycleSlot t S π p q i k f:=by
  cases t
  · exact cycleCoeff_flip .. 
  · exact cycleCoeff_flip_bar ..
theorem cycleSlot_add (t:Bool) (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (((r+1)+1)+1)) (π:Vec n→Vec ((r+1)+1))
    (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin ((r+1)+1)→MvPolynomial (Fin n) ℂ)
    (i k:Fin n) {f h:Vec n→ℂ} (fc:Smooth f) (hc:Smooth h) (fs:HasCompactSupport f) (hs:HasCompactSupport h):
    cycleSlot t S π p q i k (fun y=>f y+h y)=cycleSlot t S π p q i k f+cycleSlot t S π p q i k h:=by
  cases t <;>exact cycleCoeff_add S pr up π _ _ _ _ fc.continuous hc.continuous fs hs
theorem cycleSlot_closed (t:Bool) {S:Set (Vec n)} {π:Vec n→Vec ((r+1)+1)} (cl:CycleClosed S π)
    (p:Fin r→MvPolynomial (Fin n) ℂ) (q:Fin ((r+1)+1)→MvPolynomial (Fin n) ℂ) (k:Fin n)
    {f:Vec n→ℂ} (sm:Smooth f) (hs:HasCompactSupport f):
    (∑i,cycleSlot t S π p q i k (derivSlot t i f))=0:=by
  cases t
  · exact cl f (sm.of_le (by simp)) hs (Fin.cons (X k) p) q
  · exact cycleClosed_bar cl f (sm.of_le (by simp)) hs (Fin.cons (X k) p) q
end EAC.ResultI.Weighted15
end
