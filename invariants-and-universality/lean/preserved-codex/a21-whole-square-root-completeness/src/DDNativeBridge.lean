import DDStripe
import DDNativeCyclic
import DDNativeStatistics

noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances) {n : Nat}

def oscBefore (j : Row T (n+1)) (m : PhaseIx T e n) (h : Fin (2^n))
    (z : (PhaseIx T e n × PhaseIx T e n) × Site T e n) : State T e n :=
  stateAt T e j m (evenStripe n (angleAt T e n) h z.1.1) z.1.2 z.2

def oscAfter (j : Row T (n+1)) (m : PhaseIx T e n) (h : Fin (2^n))
    (z : (PhaseIx T e n × PhaseIx T e n) × Site T e n) : State T e n :=
  let d := evenStripe n (angleAt T e n) h z.1.1
  stateAt T e j m (finRotate _ d) z.1.2 z.2

theorem actual_joint_law (j : Row T (n+1)) (m : PhaseIx T e n) (h : Fin (2^n))
    (F : State T e n × State T e n → ℝ) :
    mean (fun z => F (oscBefore T e j m h z, oscAfter T e j m h z)) = mean F := by
  apply mean_joint_push (oscBefore T e j m h) (oscAfter T e j m h)
  intro f g
  change av (fun z => f (oscBefore T e j m h z) * g (oscAfter T e j m h z)) = av f * av g
  rw [av_pair]
  exact joint_av T e j m h f g

theorem actual_cyclic_pair (j : Row T (n+1)) (m : PhaseIx T e n) (h : Fin (2^n))
    (zr : (PhaseIx T e n × PhaseIx T e n) × Site T e n)
    {k : Nat} (hk : 2 ≤ k) (hk' : k+3 ≤ DualGauge.copies T e n)
    {t : Int} (ht : -(widthAt T e n:Int) ≤ t) (ht' : t ≤ widthAt T e n) :
    let a := angleAt T e n
    let d := evenStripe n a h zr.1.1
    let u := tick (Twist.blocks n a.q) (countCols T e n) (DualGauge.copies T e n) a.q
      m.val d.val zr.2.val k zr.1.2.val
    let jump := countCols T e n * DualGauge.copies T e n * a.q
    let l := oscBefore T e j m h zr
    let r := oscAfter T e j m h zr
    cyclicRaw (twisted T e (n+1) j) ((u:Nat)+t) =
      cyclicRaw (twisted T e n l.2) ((l.1.val:Nat)+t) ∧
    cyclicRaw (twisted T e (n+1) j) ((u+jump:Nat)+t) =
      cyclicRaw (twisted T e n r.2) ((r.1.val:Nat)+t) := by
  intro a d u jump l r
  have h := true_cyclic_pair a (blocksAt T e n j).w
    (fun z => size_twisted T e n (fromSite T e n j z)) m d (finRotate _ d)
    (odd_index n a h zr.1.1) zr.2 zr.1.2 hk hk' ht ht'
  rw [expansion]
  exact h

#print axioms actual_joint_law
#print axioms actual_cyclic_pair
end ToralAbC.Nested.Descent.Shift.Paired
