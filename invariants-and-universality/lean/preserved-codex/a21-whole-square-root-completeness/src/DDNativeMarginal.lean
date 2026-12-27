import DDNativeWindowLift
import DDNativeTrailMass

noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances) {n : Nat}

abbrev Marginal (T : Trees) (e : Tolerances) (n : Nat) :=
  PhaseIx T e n × Stripe T e n × Site T e n × Fin (DualGauge.copies T e n-4) × PhaseIx T e n

def marginalTick (x : Marginal T e n) : RowIx T e n := by
  rcases x with ⟨m,d,z,k,r⟩
  have hk := k.isLt
  refine ⟨tick (Twist.blocks n (widthAt T e n)) (countCols T e n) (DualGauge.copies T e n)
    (widthAt T e n) m.val d.val z.val (k.val+2) r.val, ?_⟩
  exact tick_bound m.isLt d.isLt z.isLt (by omega) r.isLt

theorem marginalTick_injective : Injective (marginalTick T e (n:=n)) := by
  rintro ⟨m,d,z,k,r⟩ ⟨m',d',z',k',r'⟩ h
  have he := congrArg Fin.val h
  have hk := k.isLt
  have hk' := k'.isLt
  obtain ⟨hm,hd,hz,hh,hr⟩ := tick_eq d.isLt d'.isLt z.isLt z'.isLt
    (by omega) (by omega) r.isLt r'.isLt he
  have hm' : m=m' := Fin.ext hm
  have hd' : d=d' := Fin.ext hd
  have hz' : z=z' := Fin.ext hz
  have hh' : k=k' := Fin.ext (by omega)
  have hr' : r=r' := Fin.ext hr
  subst_vars
  rfl

def marginalState (j : Row T (n+1)) (x : Marginal T e n) : State T e n :=
  match x with | ⟨m,d,z,_,r⟩ => stateAt T e j m d r z

theorem marginal_window (j : Row T (n+1)) (x : Marginal T e n)
    {t : Int} (ht : -(widthAt T e n:Int) ≤ t) (ht' : t ≤ widthAt T e n) :
    parentObs T e j (marginalTick T e x) t = stateTape T e (marginalState T e j x) t := by
  rcases x with ⟨m,d,z,k,r⟩
  let a := angleAt T e n
  have hk := k.isLt
  have hl := enough_turns T e (n:=n)
  have h := true_cyclic_window a (blocksAt T e n j).w
    (fun u => size_twisted T e n (fromSite T e n j u)) m d z r
    (l:=DualGauge.copies T e n) (k:=k.val+2) (by omega) (by omega) ht ht'
  unfold parentObs
  rw [expansion]
  exact h

theorem marginal_position (j : Row T (n+1)) (x : Marginal T e n)
    {t : Int} (ht : -(widthAt T e n:Int) ≤ t) (ht' : t ≤ widthAt T e n) :
    let u := (marginalTick T e x).val
    0 ≤ (u:Nat)+t ∧ (u:Nat)+t < ((twisted T e (n+1) j).length:Int) := by
  rcases x with ⟨m,d,z,k,r⟩
  let a := angleAt T e n
  intro u
  have hk := k.isLt
  have hl := enough_turns T e (n:=n)
  rw [expansion]
  exact twist_window_index a (blocksAt T e n j).w
    (fun z => size_twisted T e n (fromSite T e n j z)) m d z r
    (l:=DualGauge.copies T e n) (k:=k.val+2) (by omega) (by omega) ht ht'

#print axioms marginalTick_injective
#print axioms marginal_window
#print axioms marginal_position
end ToralAbC.Nested.Descent.Shift.Paired
