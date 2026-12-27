import ADCellRun

/-! Resolve displacement by Euclidean division at the true letter period.
The relative clock sum is constant even when the target starts partway
through a copy. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel TraceGauge Decoration
open scoped Classical

def endAt (u : ℤ) (q i : ℕ) : ℤ := u + i*(q:ℤ) + q - 1

def pivot (q : ℕ) (u v : ℤ) : ℤ := (1-u-v)/q - 1

theorem complements {q i j : ℕ} {u v : ℤ} (hq : 0 < q)
    (hp : (i:ℤ)+j = pivot q u v) :
    v + j*(q:ℤ) ≤ -endAt u q i ∧ -endAt u q i < v + j*(q:ℤ) + q := by
  have h : 0 < (q:ℤ) := by omega
  have he : (1-u-v)/q = (i:ℤ)+j+1 := by unfold pivot at hp; omega
  have hv := Int.emod_add_ediv_mul (1-u-v) (q:ℤ)
  rw [he,add_mul,add_mul,one_mul] at hv
  have := Int.emod_nonneg (1-u-v) h.ne'
  have := Int.emod_lt_of_pos (1-u-v) h
  unfold endAt
  omega

variable {q l N : ℕ} {x : Tape Letter} {u : ℤ} {w : Fin N → List Letter}
  {C : Code Letter}

theorem inside_at (h : runAt x u q l w) (hw : ∀ j, (w j).length = q)
    (hs : short C q) (i : Fin (N*l)) (hi : 1 ≤ i.modNat.val)
    (hj : i.modNat.val+3 ≤ l) : inside C x (endAt u q i.val) (w i.divNat) := by
  have hi' : (2:ℤ) ≤ i.modNat.val+1 := by omega
  have hj' : (i.modNat.val:ℤ)+1+1 ≤ ((l-1:ℕ):ℤ) := by omega
  apply interior_copy hs (hw _) (h i.divNat) (i.modNat.val+1)
  · have ht : (i.val:ℤ) = (i.modNat.val:ℤ)+l*i.divNat.val := by
      exact_mod_cast (Nat.mod_add_div i.val l).symm
    unfold endAt
    rw [ht]
    ring
  · exact mul_le_mul_of_nonneg_right hi' (by omega)
  · simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hj'
      (Nat.cast_nonneg (α:=ℤ) q)

theorem turns_at (h : runAt x u q l w) (hw : ∀ j, (w j).length = q)
    (hq : 0 < q) (i : Fin (N*l)) (hi : i.modNat.val+3 ≤ l)
    {z : ℤ} (hz : u+i.val*(q:ℤ) ≤ -z ∧ -z < u+i.val*(q:ℤ)+q) :
    turns x z (w i.divNat) := by
  have ht : (i.val:ℤ)*q =
      (i.divNat.val:ℤ)*l*q + (i.modNat.val:ℤ)*q := by
    have he : (i.val:ℤ) = (i.modNat.val:ℤ)+l*i.divNat.val := by
      exact_mod_cast (Nat.mod_add_div i.val l).symm
    rw [he]
    ring
  have hu : (i.modNat.val:ℤ)+2 ≤ ((l-1:ℕ):ℤ) := by omega
  have hb := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℤ) q)
  rw [add_mul] at hb
  have : 0 ≤ (i.modNat.val:ℤ)*q := by positivity
  apply interior_target hq (hw _) (h i.divNat) <;> omega

end ToralAbC.Nested.Descent.Shift
