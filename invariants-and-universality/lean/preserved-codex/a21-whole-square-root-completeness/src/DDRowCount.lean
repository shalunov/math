import DDProtected
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


variable (T : Trees) (e : Tolerances) {n N : ℕ} {d : ℝ}

theorem row_count_step (ih : goodCount T e N n d) (hd : 0 ≤ d) :
    goodCount T e N (n+1) (d + (allowance n-allowance (n+1))) := by
  intro x a j hx
  rw [total_shape,Nat.cast_mul,mul_assoc (↑(total T e n):ℝ)]
  refine loss_bound _ _ _ fun i => ?_
  obtain ⟨m,c,he⟩ := idx_exists (q:=widthAt T e n) (H:=number T e n)
    (i:=(i.val:ℤ)) (by positivity) (by exact_mod_cast i.isLt)
  rw [he,← base_eq]
  exact cell_loss T e ih hd hx m c

theorem row_count_start (N : ℕ) : goodCount T e N N 0 := by
  intro x a k _
  have hm (p : ℤ) : ¬misses T e N N x k p := by
    intro hn
    apply hn
    exact ⟨Function.update (zeroRows T) N k,Function.update_self _ _ _,
      fun i hl hh => by omega⟩
  simp [loss,hm]

theorem row_count (h : N ≤ n) : goodCount T e N n (allowance N - allowance n) := by
  induction n,h using Nat.le_induction with
  | base => simpa using row_count_start T e N
  | succ n hn ih =>
    have hd : 0 ≤ allowance N - allowance n := by
      apply sub_nonneg.mpr
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 32)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [show allowance N - allowance (n+1) =
        (allowance N-allowance n)+(allowance n-allowance (n+1)) by ring]
    exact row_count_step T e ih hd

variable [MeasurableSpace Letter] [BorelSpace Letter]

theorem level_bound (j : ∀ n, Row T n) {h : ℕ} (hn : N ≤ n) (hh : h ≤ n) :
    ((levels T e j n : Measure _) (finitePaths T e N h)ᶜ).toReal ≤ allowance N := by
  let w := twisted T e n (j n)
  have hw : w.length = widthAt T e n := size_twisted T e _ _
  have hx := row_count T e hn (cyclic w) 0 (j n) (cyclic_triple hw)
  have hp : (0:ℝ) < widthAt T e n := by exact_mod_cast (DualGauge.angleAt T e n).pos
  unfold levels
  rw [row_eval]
  rw [show (twisted T e n (j n)).length = widthAt T e n from hw,inv_mul_le_iff₀ hp]
  apply le_trans (b:=loss (misses T e N n (cyclic w) (j n)) 0 (widthAt T e n))
  · apply Finset.sum_le_sum
    intro i _
    rw [zero_add]
    split_ifs with h₁ h₂
    · exact le_rfl
    · exfalso
      obtain ⟨f,_,hf⟩ := not_not.mp h₂
      exact h₁ ⟨f,fun m hm hm' => hf m hm (hm'.trans_le hh)⟩
    · norm_num
    exact le_rfl
  exact hx.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (allowance_pos n).le) hp.le)

end ToralAbC.Nested.Descent.Shift.Paired
