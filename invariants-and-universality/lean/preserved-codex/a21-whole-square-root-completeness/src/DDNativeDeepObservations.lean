import DDNativeDeepSelected
import DDNativeWindowLift

noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances) {n : Nat}

theorem chosen_window_bounds (j : Row T (n+1)) (x : AllSheltered T e n)
    {t : Int} (ht : -(widthAt T e n:Int) ≤ t) (ht' : t ≤ widthAt T e n) :
    let u := (chooseTick T e x).val
    let J := countCols T e n * DualGauge.copies T e n * widthAt T e n
    (0 ≤ (u:Nat)+t ∧ (u:Nat)+t < ((twisted T e (n+1) j).length:Int)) ∧
    (0 ≤ (u+J:Nat)+t ∧ (u+J:Nat)+t < ((twisted T e (n+1) j).length:Int)) := by
  rcases x with ⟨m,⟨h,i⟩,z,v,r⟩
  intro u J
  let a := angleAt T e n
  let d := evenStripe n a h i
  let d' := finRotate _ d
  have hv := v.isLt
  have hl := enough_turns T e (n:=n)
  have h₁ := twist_window_index a (blocksAt T e n j).w
    (fun k => size_twisted T e n (fromSite T e n j k))
    m d z r (l:=DualGauge.copies T e n) (k:=v.val+2) (by omega) (by omega) ht ht'
  have h₂ := twist_window_index a (blocksAt T e n j).w
    (fun k => size_twisted T e n (fromSite T e n j k))
    m d' z r (l:=DualGauge.copies T e n) (k:=v.val+2) (by omega) (by omega) ht ht'
  have he : tick (Twist.blocks n a.q) (countCols T e n) (DualGauge.copies T e n) a.q
      m.val d'.val z.val (v.val+2) r.val = u+J := by
    rw [odd_index n a h i,tick_succ_stripe]
    rfl
  rw [expansion]
  exact ⟨h₁,by simpa only [he] using h₂⟩

abbrev DeeperRowIx (T : Trees) (e : Tolerances) (n d : Nat) := Fin (angleAt T e ((n+1)+d)).q

def deepParentObs (d : Nat) (j : Row T ((n+1)+d)) (i : DeeperRowIx T e n d) (t : Int) : Letter :=
  cyclicRaw (twisted T e ((n+1)+d) j) ((i.val:Nat)+t)

def deepParentAfter (d : Nat) (j : Row T ((n+1)+d)) (i : DeeperRowIx T e n d) (t : Int) : Letter :=
  let jump := countCols T e n * DualGauge.copies T e n * widthAt T e n
  cyclicRaw (twisted T e ((n+1)+d) j) ((i.val+jump:Nat)+t)

def deepBeforeState (d : Nat) (j : Row T ((n+1)+d)) (x : DeepSelected T e n d) : State T e n :=
  beforeState T e (throughTrail T e (n+1) d j x.1).1 x.2

def deepAfterState (d : Nat) (j : Row T ((n+1)+d)) (x : DeepSelected T e n d) : State T e n :=
  afterState T e (throughTrail T e (n+1) d j x.1).1 x.2

theorem deep_chosen_observations (d : Nat) (j : Row T ((n+1)+d)) (x : DeepSelected T e n d)
    {t : Int} (ht : -(widthAt T e n:Int) ≤ t) (ht' : t ≤ widthAt T e n) :
    deepParentObs T e d j (deepChooseTick T e d x) t = stateTape T e (deepBeforeState T e d j x) t ∧
    deepParentAfter T e d j (deepChooseTick T e d x) t = stateTape T e (deepAfterState T e d j x) t := by
  let p := throughTrail T e (n+1) d j x.1
  let u := (chooseTick T e x.2).val
  let J := countCols T e n * DualGauge.copies T e n * widthAt T e n
  have hticks : (deepChooseTick T e d x).val = p.2.beginAt + u :=
    trailIndex_position T e (n+1) d j x.1 (Fin.cast (next_width_eq_parent T e n).symm (chooseTick T e x.2))
  obtain ⟨h₁,h₂⟩ := chosen_window_bounds T e p.1 x.2 ht ht'
  obtain ⟨g₁,g₂⟩ := chosen_observations T e p.1 x.2 ht ht'
  constructor
  · change cyclicRaw (twisted T e ((n+1)+d) j) (((deepChooseTick T e d x).val:Nat)+t) = _
    rw [hticks,Int.natCast_add,Int.add_assoc]
    exact (cyclic_contiguous p.2 h₁.1 h₁.2).trans g₁
  · change cyclicRaw (twisted T e ((n+1)+d) j) ((((deepChooseTick T e d x).val+J):Nat)+t) = _
    rw [hticks, Nat.add_assoc p.2.beginAt u J, Int.natCast_add, Int.add_assoc]
    exact (cyclic_contiguous p.2 h₂.1 h₂.2).trans g₂

#print axioms deep_chosen_observations
end ToralAbC.Nested.Descent.Shift.Paired
