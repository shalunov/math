import PTRow
import PTLength

/-! Strict tracks on the full roster. The base is the rounded-up start
of the physical core in units of old occurrences. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

variable {m T : ℕ}

def track (a : ℕ) (f : Fin m ↪o Fin T) : Track m T where
  x i := a + (f i).val
  inc := fun _ _ h => Nat.add_lt_add_left (Fin.lt_def.mp (f.strictMono h)) _
  base := a
  lo _ := Nat.le_add_right _ _
  hi i := Nat.add_lt_add_left (f i).isLt _

variable (e : Tolerances) (w v : Word Bits 2) (j k : Row e 2)
def start (o : ℕ) := jump (angle e 1).q ((actual e 1 w j).offset (ell e 1) o)

theorem occurrence (o t : ℕ) (i : Fin (traceList e w j o t).length) :
    ∃ r : Position e 1, r.val = (start e w j o + i.val) / reps e % (slabs e * fineLen e) ∧
      (traceList e w j o t).get i = (prev w,old e 1 w j r) := by
  rw [columns_eq]
  exact preword_get (actual e 1 w j) (labels e 1 (pairLabel e) w j) (ell e 1) o t i

theorem match_read {o t p u : ℕ}
    (M : Match (traceList e w j o t) (traceList e v k p u) m) (i : Fin m) :
    prev w = prev v ∧
    signal e w j ((track (start e w j o) M.left |>.x i) / reps e % (slabs e * fineLen e)) =
    signal e v k ((track (start e v k p) M.right |>.x i) / reps e % (slabs e * fineLen e)) := by
  obtain ⟨r,hr,hx⟩ := occurrence e w j o t (M.left i)
  obtain ⟨s,hs,hy⟩ := occurrence e v k p u (M.right i)
  obtain ⟨he,ho⟩ := Prod.mk.inj (hx.symm.trans ((M.letters i).trans hy))
  refine ⟨he,?_⟩
  simp only [track, ← hr, ← hs, signal_at, ho]
end ToralAbC.Symbolic.DepthTwo
