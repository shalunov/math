module

public import Paper3.Induction
@[expose] public section

noncomputable section
open Finset MeasureTheory
namespace Paper3.Labels
variable {n : ℕ}
def allCounts (n k : ℕ) : Finset (Profile n) :=
  (Fintype.piFinset fun _ => range (k+1)).filter fun d => ∑ i, d i = k

theorem mem_counts {k : ℕ} {d : Profile n} : d ∈ allCounts n k ↔ ∑ i, d i = k := by
  rw [allCounts,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  rw [mem_range]
  have hle := single_le_sum (f:=d) (fun j _ => Nat.zero_le (d j)) (mem_univ i)
  omega

theorem sum_inc (d : Profile n) (i : Fin n) : ∑ j, inc d i j = (∑ j, d j) + 1 := by
  have h j : inc d i j = d j + if j = i then 1 else 0 := by
    by_cases he : j = i <;> simp [inc,he]
  simp [h,sum_add_distrib]

theorem count_predecessors (k : ℕ) (i : Fin n) (F : Profile n → ℝ) :
    (∑ d ∈ allCounts n (k+1), if d i = 0 then 0 else F (dec d i)) =
    ∑ d ∈ allCounts n k, F d := by
  have hh (d : Profile n) : (if d i = 0 then 0 else F (dec d i)) = (if d i ≠ 0 then F (dec d i) else 0) := by split <;> simp_all
  simp_rw [hh]
  rw [← sum_filter]
  symm
  apply sum_bij (fun d _ => inc d i)
  · intro d hd
    rw [mem_filter,mem_counts,sum_inc,mem_counts.mp hd]
    simp [inc]
  · intro d _ e _ he
    simpa only [dec_inc] using congrArg (fun z => dec z i) he
  · intro d hd
    rw [mem_filter,mem_counts] at hd
    have h := inc_dec d i hd.2
    refine ⟨dec d i,mem_counts.mpr ?_,h⟩
    have ht := sum_inc (dec d i) i
    rw [h,hd.1] at ht
    omega
  · intro d _
    rw [dec_inc]

theorem count_zero (n : ℕ) : allCounts n 0 = {0} := by
  ext d
  rw [mem_counts,mem_singleton,sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (d i))]
  exact ⟨fun h => funext fun i => h i (mem_univ i),by rintro rfl; simp⟩

theorem convolve_sum {α : Type} (S : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ a, Continuous (f a)) (b L : ℝ) :
    (∑ a ∈ S, convolve b (f a) L) = convolve b (fun s => ∑ a ∈ S, f a s) L := by
  simp only [convolve,mul_sum]
  symm
  apply intervalIntegral.integral_finsetSum
  intro a _
  exact (Continuous.mul (by fun_prop) (hf a)).intervalIntegrable _ _

theorem counts_kernel (V : Spin n → ℝ) (y x : Spin n) (k : ℕ) (L : ℝ) :
    ∑ d ∈ allCounts n k, walk V y k d x L = loopTerm V 1 L x y k := by
  induction k generalizing x L with
  | zero =>
    rw [count_zero,sum_singleton,walk,loopTerm,iter,seed]
    by_cases h : x = y
    · simp [h]
    · simp [h,Ne.symm h]
  | succ k ih =>
    simp only [walk,chronological_step]
    rw [sum_comm]
    have hc i : Continuous (fun s => loopTerm V 1 s (flip i x) y k) := by
      have ha : Continuous (iter V 1 (seed y) k (flip i x)) :=
        iter_cont (fun z => by unfold seed; exact continuous_const) _ _
      exact Continuous.mul (by fun_prop) ha
    rw [intervalIntegral.integral_finsetSum (f:=fun i s =>
      Real.exp ((L-s)*V x) * loopTerm V 1 s (flip i x) y k)
      (fun i _ => (Continuous.mul (by fun_prop) (hc i)).intervalIntegrable _ _)]
    apply sum_congr rfl
    intro i _
    rw [count_predecessors k i (fun d => convolve (V x) (walk V y k d (flip i x)) L),
      convolve_sum _ (fun d => walk V y k d (flip i x)) (fun _ => walk_cont _ _ _ _ _)]
    simp only [ih,convolve]
end Paper3.Labels
