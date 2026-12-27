import DDOverlapScore
import DDCost

/-! Linearize the native turns and columns. Read any prescribed cell
inside two consecutive copies of the target parent row. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n : ℕ}

abbrev number (n : ℕ) := (DualGauge.actual T e n).cells
abbrev total (n : ℕ) := widthAt T e n * number T e n
abbrev period (n : ℕ) := ticksAt T e n * widthAt T e n

theorem ticks_pos (n : ℕ) : 0 < ticksAt T e n :=
  Nat.mul_pos (Nat.pow_pos (by have := big n; omega)) (by have := enough_copies T e n; omega)

theorem period_pos (n : ℕ) : 0 < period T e n :=
  Nat.mul_pos (ticks_pos T e n) (DualGauge.angleAt T e n).pos

theorem total_shape (n : ℕ) : widthAt T e (n+1) = total T e n * period T e n := by
  unfold total period ticksAt copiesAt widthAt
  rw [DualGauge.next_q,(DualGauge.actual T e n).columns]
  unfold Channel.Bank.L span
  simp only [mul_one,number,slots]
  ring

def idx {q H : ℕ} (m : Fin q) (c : Fin H) : ℤ := m.val*(H:ℤ)+c.val

theorem idx_range {q H : ℕ} (m : Fin q) (c : Fin H) :
    0 ≤ idx m c ∧ idx m c < ((q*H:ℕ):ℤ) := by
  have hh := mul_le_mul_of_nonneg_right (show (m.val:ℤ)+1 ≤ q by omega)
    (Nat.cast_nonneg (α:=ℤ) H)
  rw [add_mul,one_mul] at hh
  unfold idx
  rw [Nat.cast_mul]
  exact ⟨by positivity,by omega⟩

theorem base_eq (a : ℤ) (m : Fin (widthAt T e n)) (c : Fin (number T e n)) :
    cellBase T e (n:=n) a m c = a+idx m c*period T e n := by
  unfold cellBase idx period ticksAt copiesAt widthAt
  dsimp only
  rw [(DualGauge.actual T e n).columns]
  simp only [Channel.Bank.L,span,mul_one,Nat.cast_mul,number,slots]
  ring

theorem idx_exists {q H : ℕ} {i : ℤ} (hi : 0 ≤ i) (hh : i < ((q*H:ℕ):ℤ)) :
    ∃ m : Fin q, ∃ c : Fin H, i = idx m c := by
  let a : Fin (q*H) := ⟨i.toNat,by omega⟩
  obtain ⟨⟨m,c⟩,he⟩ := finProdFinEquiv.surjective a
  refine ⟨m,c,?_⟩
  have hz : (a.val:ℤ) = i := Int.toNat_of_nonneg hi
  rw [← he,finProdFinEquiv_apply_val,Nat.cast_add,Nat.cast_mul] at hz
  rw [← hz,idx]
  ring

def doubled (y : Tape Letter) (b : ℤ) (w : List Letter) :=
  occurs y b w ∧ occurs y (b+w.length) w

theorem target_run {y : Tape Letter} {b i : ℤ} {k : Row T (n+1)}
    (hy : doubled y b (twisted T e (n+1) k)) (hi : 0 ≤ i)
    (hh : i < 2*(total T e n:ℤ)) :
    ∃ (d : Fin (number T e n)) (r : ℤ) (s : ℕ),
      i = r*(number T e n:ℤ)+d.val ∧ 1 ≤ s ∧ s ≤ widthAt T e n ∧
      runAt y (b+i*period T e n+s) (widthAt T e n) (copiesAt T e n) (cellWord T e k d) := by
  by_cases ha : i < total T e n
  · obtain ⟨m,d,he⟩ := idx_exists (q:=widthAt T e n) (H:=number T e n) hi ha
    obtain ⟨s,hs,hq,hu⟩ := cell_run T e hy.1 m d
    rw [base_eq,← he] at hu
    exact ⟨d,m.val,s,he,hs,hq,hu⟩
  have h₁ : 0 ≤ i-total T e n := by omega
  have h₂ : i-total T e n < total T e n := by omega
  obtain ⟨m,d,he⟩ := idx_exists (q:=widthAt T e n) (H:=number T e n) h₁ h₂
  obtain ⟨s,hs,hq,hu⟩ := cell_run T e hy.2 m d
  have hz : (twisted T e (n+1) k).length = total T e n * period T e n :=
    (size_twisted T e _ _).trans (total_shape T e n)
  rw [base_eq,hz,Nat.cast_mul,← he] at hu
  refine ⟨d,m.val+(widthAt T e n:ℤ),s,?_,hs,hq,?_⟩
  · unfold idx total at he
    rw [Nat.cast_mul] at he
    rw [add_mul]
    omega
  convert hu using 1
  ring

end ToralAbC.Nested.Descent.Shift.Paired
