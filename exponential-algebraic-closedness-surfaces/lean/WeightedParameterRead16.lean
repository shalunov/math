module
public import WeightedHeldPhysicalRead16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 Block16
variable {a b n m:ℕ}
def baseSlot (a b:ℕ)(i:Fin b):Fin (a+(b+b)):=Fin.natAdd a (Fin.castAdd b i)
def expoSlot (a b:ℕ)(i:Fin b):Fin (a+(b+b)):=Fin.natAdd a (Fin.natAdd b i)
def slots (v:Vec a)(H:Rows b n)(y:Vec n):Vec (a+(b+b)):=Fin.append v (pitchSlots H y)
def heldParameter (P:MvPolynomial (Vars a m n b) ℂ):MvPolynomial (Vars (a+(b+b)) m n b) ℂ:=
  rename (Sum.map (Fin.castAdd (b+b)) id) P
def flatFamily (f:Vec 3→Vec n)(H:Rows b n)(P:MvPolynomial (Vars a 3 n b) ℂ)(v:Vec a)(t:ℂ)(z:Plane):ℂ:=
  eval (env v (vecClock (t,z)) (f (vecClock (t,z))) (fun i=>Complex.exp (lin (H i) (f (vecClock (t,z)))))) P
theorem slots_base (v:Vec a)(H:Rows b n)(y:Vec n)(j:Fin b):slots v H y (baseSlot a b j)=addMap H y j:=by
  unfold slots baseSlot;rw [Fin.append_right];exact Fin.append_left ..
theorem reanchor_family (f:Vec 3→Vec n)(H:Rows b n)(P:MvPolynomial (Vars a 3 n b) ℂ)(v:Vec a)(y:Vec n)(t:ℂ):
    fiberValue f H (baseSlot a b) (expoSlot a b) (slots v H y) t (heldParameter P)=flatFamily f H P v t:=by
  funext z;unfold fiberValue flatFamily value heldParameter;rw [eval_rename];congr 2
  funext j;cases j with
  | inl i=>
    change slots v H y (Fin.castAdd (b+b) i)=v i
    exact Fin.append_left ..
  | inr j=>
    rcases j with j|j
    · rfl
    · rcases j with j|j
      · rfl
      · change slots v H y (expoSlot a b j)*Complex.exp (Raw16.shift H (baseSlot a b) (slots v H y) _ j)=_
        unfold slots expoSlot Raw16.shift baseSlot
        rw [Fin.append_right,Fin.append_right]
        exact pitch_exact H _ y j
end EAC.ResultI.Weighted15.Divisor16
end
