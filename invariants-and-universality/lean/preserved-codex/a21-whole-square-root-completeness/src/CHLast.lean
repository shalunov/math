import CHTurn

/-! The stronger guard on the last step may cross a turn boundary.
For previous generations we use the established Scale.R invariant. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
variable (T : Trees) (e : Tolerances)
variable {n t o a p b : ℕ} {α : ℝ}

def turn (n : ℕ) := (bank T e n).k*reps T e n*(θ T e n).q

theorem turn_physical (ha : 0 < α) (ha' : α < 1/7) (j k : Row T (n+1))
    (i : (bank T e n).Ix)
    (hd : code T (n+1) j (i.castLE (bank T e n).F.grid.wide) ≠
      code T (n+1) k (i.castLE (bank T e n).F.grid.wide))
    (sep : ∀ x y : Row T n, code T n x i ≠ code T n y i →
      Replacement.Apart (θ T e n).q (Scale.R n) α (decorated T e n x) (decorated T e n y))
    (ho : o+a ≤ (θ T e (n+1)).q) (hp : p+b ≤ (θ T e (n+1)).q)
    (ha₁ : turn T e n ≤ a) (hb₁ : turn T e n ≤ b) :
    α*(if i.val < Variable.rank T n then 1-6/(radix n:ℝ) else 7/8)
      -1/(Scale.R n:ℝ)-1/(Scale.R (n+1):ℝ) <
    fbar (crop (decorated T e (n+1) j) o a) (crop (decorated T e (n+1) k) p b) := by
  rw [← decorated_size T e (n+1) j,packet_twist] at ho
  rw [← decorated_size T e (n+1) k,packet_twist] at hp
  rw [packet_twist,packet_twist]
  have hJ : 40 ≤ (bank T e n).F.grid.J :=
    (Nat.le_mul_of_pos_right _ (Scale.R_pos (n+1))).trans (group_number T e n)
  refine (bank T e n).turn_pass (code T (n+1) j) (code T (n+1) k) i
    (packets T e n j) (packets T e n k) (guard_R n) (guard_R (n+1))
    (guard_reps T e n) hJ (prime_floor n) ha ha' hd ?_ ho hp ha₁ hb₁
  intro x y hxy
  apply sep (sourceRow T e n j x) (sourceRow T e n k y)
  rw [source_formula,source_formula]
  exact hxy

theorem at_birth (h : t+1 ≤ Variable.rank T (n+1)) (ht : ¬t+1 ≤ Variable.rank T n) :
    marginAt T t = beta n/2 := by
  have h₀ : born T (t+1) ≤ n+1 := (born_iff T _ _).mpr h
  have h₁ : ¬ born T (t+1) ≤ n := mt (born_iff T _ _).mp ht
  rw [marginAt,show born T (t+1)-1 = n by omega]

theorem half_floor (n : ℕ) : (7:ℝ)/8 ≤ 1-6/(radix n:ℝ) := by
  have ht : (4096:ℝ) ≤ radix n := by exact_mod_cast big n
  rw [le_sub_comm,div_le_iff₀ (by linarith)]
  linarith

theorem on_turn (h : t+1 ≤ Variable.rank T (n+1))
    (j k : Row T (n+1)) (hne : π T h j ≠ π T h k)
    (ho : o+a ≤ (θ T e (n+1)).q) (hp : p+b ≤ (θ T e (n+1)).q)
    (ha : turn T e n ≤ a) (hb : turn T e n ≤ b) :
    marginAt T t < fbar (crop (decorated T e (n+1) j) o a)
      (crop (decorated T e (n+1) k) p b) := by
  have ht₀ : t+1 ≤ Variable.rank T n+1 := by have := rank_step T n; omega
  rw [ne_eq,← (expose T h).injective.eq_iff,expose_row,expose_row] at hne
  obtain ⟨d,hne⟩ := Function.ne_iff.mp hne
  let i : (bank T e n).Ix := d.castLE ht₀
  by_cases ht : t+1 ≤ Variable.rank T n
  · have hi : i.val < Variable.rank T n := d.isLt.trans_le ht
    have hγ : marginAt T t ≤ 1/16 := by
      unfold marginAt; linarith [beta_small (born T (t+1)-1)]
    have hα : 0 < reserve (marginAt T t) n := by
      unfold reserve; linarith [(R_recip n).1,margin_pos T t]
    have hα' : reserve (marginAt T t) n < 1/7 := by unfold reserve; linarith [(R_recip n).2]
    have hh := turn_physical T e hα hα' j k i hne (by
      intro x y hxy
      apply persistence T e t n ht x y
      intro he
      have hq := congrArg (expose T ht) he
      rw [expose_row,expose_row] at hq
      exact hxy (congrFun hq d)) ho hp ha hb
    rw [ite_eq_left hi] at hh
    have hr := (reserve_step (γ:=marginAt T t) n).trans (step_debt n hα hα')
    exact lt_of_le_of_lt (le_trans (by unfold reserve; linarith [(R_recip (n+1)).1]) hr) hh
  · have hh := turn_physical T e (beta_pos n) (by linarith [beta_small n]) j k i hne (by
      intro x y hxy
      exact all_rows T e n x y (fun he => hxy (by rw [he]))) ho hp ha hb
    rw [at_birth T h ht]
    apply lt_of_le_of_lt _ hh
    have hh' : (7:ℝ)/8 ≤ (if i.val < Variable.rank T n then 1-6/(radix n:ℝ) else 7/8) :=
      by split; exact half_floor n; exact le_rfl
    linarith [beta_pos n,beta_loss n,mul_le_mul_of_nonneg_left hh' (beta_pos n).le]

end ToralAbC.Nested.Channel
