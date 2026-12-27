import DGNames

/-! A single last-step inequality works both at the ordinary induction
guard and for any interval at least as long as one turn. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances)
variable {n t o a p b : ℕ} {α : ℝ}

def wide (n a : ℕ) :=
  40*(angleAt T e n).q*((actual T e n).period 1 * copies T e n) ≤ a

theorem enough (h : (angleAt T e (n+1)).q ≤ a*Scale.R (n+1)) : wide T e n a := by
  have hh : (actual T e n).k = (actual T e n).F.grid.J * (actual T e n).period 1 := by
    simpa using (actual T e n).period_scale 1
  rw [next_q,hh] at h
  exact width_guard (angleAt T e n).pos (Scale.R_pos (n+1)) (many_groups T e n) h

def allAt (n : ℕ) (α : ℝ) :=
  ∀ j k : Row T n, j ≠ k →
    Replacement.Apart (angleAt T e n).q (Scale.R n) α (twisted T e n j) (twisted T e n k)

def prefixAt (h : t ≤ Variable.rank T n) (α : ℝ) :=
  ∀ j k : Row T n, π T h j ≠ π T h k →
    Replacement.Apart (angleAt T e n).q (Scale.R n) α (twisted T e n j) (twisted T e n k)

def changed (n : ℕ) (j k : Row T (n+1)) (d : ℕ) (hd : d ≤ Variable.rank T n+1) :=
  let hw := hd.trans (actual T e n).F.grid.wide
  trim hw (code T (n+1) j) ≠ trim hw (code T (n+1) k)

def separates (n : ℕ) (i : (actual T e n).Ix) (α : ℝ) :=
  ∀ x y : Row T n, code T n x i ≠ code T n y i →
    Replacement.Apart (angleAt T e n).q (Scale.R n) α (twisted T e n x) (twisted T e n y)

theorem local_sep (i : (actual T e n).Ix) (j k : Row T (n+1)) (hs : separates T e n i α) :
    Replacement.Input.Local (blocksAt T e n j) (blocksAt T e n k)
      (readDigit T (actual T e n) (code T (n+1) j) i)
      (readDigit T (actual T e n) (code T (n+1) k) i) (Scale.R n) α := by
  intro x y hxy
  apply hs (fromSite T e n j x) (fromSite T e n k y)
  rw [old_field,old_field]
  exact hxy

theorem pass (j k : Row T (n+1)) (hd : t ≤ Variable.rank T n+1)
    (hn : changed T e n j k t hd) (ha : 0 < α) (ha' : α < 1/7)
    (hs : ∀ i : (actual T e n).Ix, i.val < t → separates T e n i α)
    (ho : o+a ≤ (twisted T e (n+1) j).length) (hp : p+b ≤ (twisted T e (n+1) k).length)
    (ht : wide T e n a) (hu : wide T e n b) :
    α*(if t ≤ Variable.rank T n then 1-6/(radix n:ℝ) else 7/8)
      -1/(Scale.R n:ℝ)-1/(Scale.R (n+1):ℝ) <
      fbar (crop (twisted T e (n+1) j) o a) (crop (twisted T e (n+1) k) p b) := by
  let B := actual T e n
  obtain ⟨i,hi,hg⟩ := prefix_diff B hd (code T (n+1) j) (code T (n+1) k) hn
  rw [expansion] at ho hp
  rw [expansion,expansion]
  have hh := step T B (code T (n+1) j) (code T (n+1) k) i (blocksAt T e n j)
    (blocksAt T e n k) (guard_R n) (guard_R (n+1)) (many_copies T e n) (prime_floor n)
    ha ha' hg (local_sep T e i j k (hs i hi)) ho hp ht hu
  refine lt_of_le_of_lt ?_ hh
  refine sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left ?_ ha.le) le_rfl) le_rfl
  split
  · rename_i h
    rw [ite_eq_left (show i.val < B.F.r from hi.trans_le h)]
  · split
    · exact half_floor n
    · exact le_rfl

theorem from_all (hs : allAt T e n α) (i : (actual T e n).Ix) : separates T e n i α :=
  fun x y he => hs x y (fun h => he (by rw [h]))

theorem from_prefix (ht : t ≤ Variable.rank T n) (hs : prefixAt T e ht α)
    (i : (actual T e n).Ix) (hi : i.val < t) : separates T e n i α := by
  intro x y hxy
  apply hs x y
  intro he
  have hh := congrArg (expose T ht) he
  rw [expose_row,expose_row] at hh
  exact hxy (congrFun hh (⟨i.val,hi⟩ : Fin t))

end ToralAbC.Nested.DualGauge
