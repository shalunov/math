module
public import WeightedMeasuredDarg16
public import StrictPrintedPitchData16
@[expose] public section
noncomputable section
set_option maxHeartbeats 850000
open Set Filter Topology Metric Function MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open Phase15 StrictCone StrictCone.Freeze15 Count.HP EACJensen16 EACJensen16.Raw16 Block16
variable {b n m:ℕ}
abbrev RawVars (m n b:ℕ):=Fin m⊕Fin n⊕Fin b
def heldForm (P:MvPolynomial (RawVars m n b) ℂ):Form b m n:=rename Sum.inr P
def physicalRead (f:Vec m→Vec n)(H:Rows b n)(P:MvPolynomial (RawVars m n b) ℂ)(v:Vec m):ℂ:=
    eval (Sum.elim v (Sum.elim (f v) (fun i=>Complex.exp (lin (H i) (f v))))) P
theorem exact_held (f:Vec m→Vec n)(H:Rows b n)(P:MvPolynomial (RawVars m n b) ℂ)(y:Vec n)(v:Vec m):
    value f H (Fin.castAdd b) (Fin.natAdd b) (pitchSlots H y) v (heldForm P)=physicalRead f H P v:=by
  unfold value heldForm physicalRead;rw [eval_rename];congr 2
  funext j;rcases j with j|j
  · rfl
  · rcases j with j|j
    · rfl
    · exact pitch_exact H _ _ j
def flatRead (f:Vec 3→Vec n)(H:Rows b n)(P:MvPolynomial (RawVars 3 n b) ℂ)(t:ℂ)(z:Plane):ℂ:=physicalRead f H P (vecClock (t,z))
theorem reanchor (f:Vec 3→Vec n)(H:Rows b n)(P:MvPolynomial (RawVars 3 n b) ℂ)(y:Vec n)(t:ℂ):
    fiberValue f H (Fin.castAdd b) (Fin.natAdd b) (pitchSlots H y) t (heldForm P)=flatRead f H P t :=by funext z;exact exact_held f H P y (vecClock (t,z))
theorem calibrated (H:Rows b n)(y:Vec n)(j:Fin b):pitchSlots H y (Fin.castAdd b j)=addMap H y j:=Fin.append_left .. 
end EAC.ResultI.Weighted15.Divisor16
end
