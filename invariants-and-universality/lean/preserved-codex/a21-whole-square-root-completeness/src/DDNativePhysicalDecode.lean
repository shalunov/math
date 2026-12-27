import DDNativePhysicalWeak
import DGNativeDecode
open ToralAbC Set MeasureTheory Filter
open scoped ENNReal Topology Classical
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration Variable ToralAbC.Nested.Descent.Shift
set_option warningAsError true
theorem occurs_period_at_multiple (w : List Letter) (q : ℕ) (hw : w.length = q)
    (j : ℕ) (k : ℤ) : occurs (Paired.shiftTo (cyclic w) (j : ℤ)) (k*q-j) w := by
  intro i hi
  unfold Paired.shiftTo cyclic
  have h : (j : ℤ) + (k * q - j + i) = (i : ℤ) + k*q := by omega
  rw [h, hw, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (hw ▸ hi)), Int.toNat_natCast]
  simp [List.getElem?_eq_getElem hi]
theorem decode_stage_grid (T : Trees) (e : Tolerances) (n : ℕ)
    (c : Fin (angleAt T e (n+2)).q) (r : Fin (phaseAt T e (n+2)).s.val)
    (u v : ℝ) (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1) :
    decodeCenter T e n (stageItinerary T e (n+2)
       (((phaseAt T e (n+2)).H (cut (bits T) (n+2))).torus
          (πT ⟨((c.val : ℝ)+u)/(angleAt T e (n+2)).q,
            ((r.val : ℝ)+v)/(phaseAt T e (n+2)).s.val⟩))) =
      some (- (Decoration.j (angleAt T e (n+2)) c.val : ℤ), physicalRow T e (n+2) r) := by
  rw [stageItinerary_on_grid T e (n+2) c r u v hu hu' hv hv']
  apply (decodeCenter_some T e n _ _).mpr
  let a := angleAt T e (n+2)
  let j := Decoration.j a c.val
  let w := twisted T e (n+2) (physicalRow T e (n+2) r)
  change -(j : ℤ) ≤ 0 ∧ 0 < -(j : ℤ) + a.q ∧
    Paired.triple (Paired.shiftTo (cyclic w) (j : ℤ)) (-(j : ℤ)) w a.q
  have hw : w.length = a.q := size_twisted T e _ _
  have hj : (j : ℤ) < a.q := by exact_mod_cast (Decoration.j_spec a c.val).1
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · have h : -(j : ℤ) - a.q = (-1 : ℤ) * a.q - j := by omega
    rw [h]
    exact occurs_period_at_multiple w a.q hw j (-1)
  · simpa using occurs_period_at_multiple w a.q hw j 0
  · simpa [sub_eq_add_neg, add_comm] using occurs_period_at_multiple w a.q hw j 1

theorem column_of_start (a : Angle) (c : Fin a.q) :
    (a.p * (Decoration.j a c.val)) % a.q = c.val := by
  have hh := (Decoration.j_spec a c.val).2
  change (a.p * _) % a.q = c.val % a.q at hh
  simpa only [Nat.mod_eq_of_lt c.isLt] using hh

#print axioms decode_stage_grid
#print axioms column_of_start
end ToralAbC.Nested.DualGauge.Native
