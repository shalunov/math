module

public import SKPeriodicGreenInverse
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section


noncomputable section
open Set Filter Finset

namespace SK.PhysicalRenewal.Mehl

def orderedPrefix {m : ℕ} (d : Fin (m+1) → ℝ) (i : ℕ) : ℝ :=
  ∑ j∈range i, if h : j<m+1 then d ⟨j,h⟩ else 0

private theorem orderedPrefix_step {m : ℕ} (d : Fin (m+1)→ℝ) (i : Fin (m+1)) :
    orderedPrefix d (i.val+1)=orderedPrefix d i.val+d i := by
  unfold orderedPrefix
  rw [Finset.sum_range_succ,dif_pos i.isLt]

private theorem orderedPrefix_total {m : ℕ} (d : Fin (m+1)→ℝ) :
    orderedPrefix d (m+1)=∑ i,d i := by
  unfold orderedPrefix
  exact (Finset.sum_fin_eq_sum_range d).symm

private theorem orderedPrefix_zero {m : ℕ} (d : Fin (m+1)→ℝ) :
    orderedPrefix d 0=0 := rfl

/-- Actual elapsed time around the finite positive-gap calendar, starting at
the chosen physical endpoint. This uses ordinary ordered sums of the very
same segment lengths; the full time is exactly the sum of all segments. -/
def actualRootedTime {m : ℕ} (d : Fin (m+1)→ℝ) (r i : Fin (m+1)) : ℝ :=
  if r.val ≤ i.val then orderedPrefix d i.val-orderedPrefix d r.val
  else (∑ j,d j)+orderedPrefix d i.val-orderedPrefix d r.val

/-- The exact rooted circle clock is realized by ordinary cumulative sums
at every endpoint of any finite ordered calendar, including one or two
segments. No assumed compatibility of separate clocks is used. -/
def actualRootedPeriodicClock {m : ℕ} (d : Fin (m+1)→ℝ) (r : Fin (m+1)) :
    RootedPeriodicClock d (∑ i,d i) (finRotate (m+1)) r where
  time := actualRootedTime d r
  start := by simp [actualRootedTime]
  ordinary i hi := by
    by_cases hlast : i=Fin.last m
    · have hR : finRotate (m+1) i=0 := hlast ▸ finRotate_last
      have hr0 : 0≠r := by simpa only [hR] using hi
      have hr : ¬r.val ≤ (0:Fin (m+1)).val := by
        have h0 : (0:Fin (m+1)).val=0 := rfl
        intro ht
        exact hr0 (Fin.ext (by omega))
      have hri : r.val ≤ i.val := by rw [hlast,Fin.val_last]; omega
      have htot : orderedPrefix d (i.val+1)=∑ j,d j := by simpa only [hlast,Fin.val_last] using orderedPrefix_total d
      rw [hR,actualRootedTime,actualRootedTime,if_neg hr,if_pos hri]
      have hzero : orderedPrefix d (0:Fin (m+1)).val=0 := orderedPrefix_zero d
      rw [hzero,add_zero]
      linarith only [orderedPrefix_step d i,htot]
    · have hR : (finRotate (m+1) i).val=i.val+1 := coe_finRotate_of_ne_last hlast
      have hneq : (finRotate (m+1) i).val≠r.val := fun h => hi (Fin.ext h)
      by_cases hri : r.val ≤ i.val
      · have hRn : r.val ≤ (finRotate (m+1) i).val := by omega
        rw [actualRootedTime,actualRootedTime,if_pos hRn,if_pos hri,hR,orderedPrefix_step]
        ring
      · have hRn : ¬r.val ≤ (finRotate (m+1) i).val := by omega
        rw [actualRootedTime,actualRootedTime,if_neg hRn,if_neg hri,hR,orderedPrefix_step]
        ring
  seam i hi := by
    by_cases hlast : i=Fin.last m
    · have hr0 : r=0 := hi.symm.trans (hlast ▸ finRotate_last)
      have hri : r.val ≤ i.val := by rw [hlast,Fin.val_last]; omega
      have htot : orderedPrefix d (i.val+1)=∑ j,d j := by simpa only [hlast,Fin.val_last] using orderedPrefix_total d
      rw [actualRootedTime,if_pos hri,hr0]
      have hzero : orderedPrefix d (0:Fin (m+1)).val=0 := orderedPrefix_zero d
      rw [hzero,sub_zero]
      linarith only [orderedPrefix_step d i,htot]
    · have hR : r.val=i.val+1 := (congrArg Fin.val hi).symm.trans (coe_finRotate_of_ne_last hlast)
      have hri : ¬r.val ≤ i.val := by omega
      rw [actualRootedTime,if_neg hri,hR,orderedPrefix_step]
      ring

/-- Literal cumulative-calendar version of the exact physical inverse
matrix column, with the actual total period and actual segment lengths. -/
theorem actual_calendar_green_inverse {m : ℕ} {Ω : ℝ} (hΩ : 0<Ω)
    (d : Fin (m+1)→ℝ) (hd : ∀i,0<d i) (r : Fin (m+1)) (v : Fin (m+1)→ℝ) :
    calendarPrecision Ω d (finRotate (m+1))
      (fun i => loopGreen Ω (∑ j,d j) (actualRootedTime d r i)) v = v r := by
  have hβ : 0<∑ j,d j := Finset.sum_pos (fun j _ => hd j) Finset.univ_nonempty
  exact actual_periodic_green_precision_column hΩ hβ d hd (finRotate (m+1)) r
    (actualRootedPeriodicClock d r) v

#print axioms actual_calendar_green_inverse
end SK.PhysicalRenewal.Mehl
