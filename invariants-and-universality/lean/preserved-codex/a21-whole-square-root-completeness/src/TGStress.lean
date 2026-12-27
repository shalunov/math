import TGUniform

/-! A strict stress test on the exact same offending pair of row
numbers in both physical decorated languages. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.TraceGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
variable (T : Trees) (e : Tolerances)

theorem first_class (n : ℕ) :
    prefixAt T e (level_one T n) (reserve (1/16) (n+1)) := by
  induction n with
  | zero =>
    intro j k hn o a p b ho hp ha hb
    rw [ne_eq,← (expose T (level_one T 0)).injective.eq_iff,expose_row,expose_row] at hn
    have hw : 1 ≤ Variable.rank T 0+1 := le_rfl
    have hd : changed T e 0 j k 1 hw := hn
    have he := pass T e j k hw hd (by norm_num : (0:ℝ) < 1/8) (by norm_num)
      (fun i _ => from_all T e (first_scale T e) i) ho hp (enough T e ha) (enough T e hb)
    rw [ite_eq_right (show ¬1 ≤ Variable.rank T 0 from Nat.not_succ_le_zero _)] at he
    apply le_trans _ he.le
    unfold reserve
    linarith [R_step 0,(R_recip 0).2]
  | succ n ih =>
    intro j k hn o a p b ho hp ha hb
    let hw := (level_one T n).trans (Nat.le_succ _)
    have hd : changed T e (n+1) j k 1 hw := by
      rw [ne_eq,← (expose T (level_one T (n+1))).injective.eq_iff,expose_row,expose_row] at hn
      exact hn
    have hα : 0 < reserve (1/16) (n+1) := by unfold reserve; linarith [(R_recip (n+1)).1]
    have hα' : reserve (1/16) (n+1) < 1/7 := by unfold reserve; linarith [(R_recip (n+1)).2]
    have he := pass T e j k hw hd hα hα' (from_prefix T e (level_one T n) ih)
      ho hp (enough T e ha) (enough T e hb)
    rw [ite_eq_left (level_one T n)] at he
    exact (reserve_step _).trans ((step_debt _ hα hα').trans he.le)

theorem strict_test (n : ℕ) (hn : 16 < n+1) :
    ∃ i : Fin (n+1),
      (∀ g, move T (level_one T n) g (π T (level_one T n) (origin T n)) ≠
        π T (level_one T n) (probe T n i)) ∧
      fbar (Variable.name T e true (n+1) (origin T n))
        (Variable.name T e true (n+1) (probe T n i)) < 1/16 ∧
      1023/1024 ≤ fbar (List.ofFn (read T e n (origin T n)))
        (List.ofFn (read T e n (probe T n i))) ∧
      ∀ o a p b : ℕ, o+a ≤ (angleAt T e (n+1)).q → p+b ≤ (angleAt T e (n+1)).q →
        (angleAt T e (n+1)).q ≤ a*Scale.R (n+1) → (angleAt T e (n+1)).q ≤ b*Scale.R (n+1) →
        1/16 < fbar (crop (twisted T e (n+1) (origin T n)) o a)
          (crop (twisted T e (n+1) (probe T n i)) p b) := by
  obtain ⟨i,ha,hb,_⟩ := stress_test T e n hn
  refine ⟨i,ha,hb,reading_probe T e n i,?_⟩
  intro o a p b ho hp ht hu
  have h := first_class T e n _ _ (distinct_level T n (level_one T n) i) o a p b
    (ho.trans_eq (size_twisted T e _ _).symm) (hp.trans_eq (size_twisted T e _ _).symm) ht hu
  exact lt_of_lt_of_le (by unfold reserve; linarith [(R_recip (n+1)).1]) h

end ToralAbC.Nested.TraceGauge
