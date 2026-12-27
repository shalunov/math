import CHSeeding

/-! A quantitative invariant for all later stages of an already
separated level. The bound uses only the actual scheduled parameters. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

theorem relax {α β : ℝ} {n t : ℕ} {T : Trees} {e : Tolerances} {h : t ≤ Variable.rank T n}
    (h₁ : β ≤ α) (h₂ : distinctAt T e h α) : distinctAt T e h β :=
  fun j k hne o a p b ho hp ha hb => h₁.trans (h₂ j k hne o a p b ho hp ha hb)

theorem R_triple (n : ℕ) : 3*Scale.R n ≤ Scale.R (n+1) := by
  have h := (Scale.separation_parameters n).2.1
  have ht := Scale.p_bound n
  have he := Nat.le_mul_of_pos_right (40*Scale.p (n+1)) (Scale.debt_pos n)
  omega

theorem R_real (n : ℕ) : (128:ℝ) ≤ Scale.R n := by exact_mod_cast R_large n

theorem R_recip (n : ℕ) : 0 < 1/(Scale.R n:ℝ) ∧ 1/(Scale.R n:ℝ) ≤ 1/128 := by
  have h := R_real n
  exact ⟨by apply one_div_pos.mpr; linarith,one_div_le_one_div_of_le (by norm_num) h⟩

theorem R_step (n : ℕ) : 3*(1/(Scale.R (n+1):ℝ)) ≤ 1/(Scale.R n:ℝ) := by
  have h : (3:ℝ)*Scale.R n ≤ Scale.R (n+1) := by exact_mod_cast R_triple n
  have ha := R_real n
  have hb := R_real (n+1)
  rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

def reserve (γ : ℝ) (n : ℕ) := γ + 4*(1/(Scale.R n:ℝ))

theorem reserve_step {γ : ℝ} (n : ℕ) :
    reserve γ (n+1) ≤ reserve γ n - 2/(Scale.R n:ℝ)-1/(Scale.R (n+1):ℝ) := by
  unfold reserve
  rw [show (2:ℝ)/Scale.R n = 2*(1/Scale.R n) by ring]
  linarith [(R_recip n).1,R_step n]

variable (T : Trees) (e : Tolerances)
variable {n t m : ℕ} {γ : ℝ}

theorem persist (ht : t ≤ Variable.rank T n) (hγ : 0 < γ) (hγ' : γ ≤ 1/16)
    (base : distinctAt T e ht (reserve γ n)) (hm : n ≤ m) :
    distinctAt T e (ht.trans (rank_mono T hm)) (reserve γ m) := by
  induction m, hm using Nat.le_induction with
  | base => exact base
  | succ m hm ih =>
    have h := R_recip m
    have hp : 0 < reserve γ m := by unfold reserve; linarith [h.1]
    have hs : reserve γ m < 1/7 := by unfold reserve; linarith [h.2]
    exact relax (reserve_step m) (inherited_step T e _ hp hs ih)

theorem after_birth (ht : t ≤ Variable.rank T n + 1) (ht' : t ≤ Variable.rank T (n+1))
    (hγ : 0 < γ) (hγ' : γ ≤ 1/16)
    (hl : 4*(1/(Scale.R n:ℝ)) ≤ γ) (hs : allRows T e n (2*γ)) (hm : n+1 ≤ m) :
    distinctAt T e (ht'.trans (rank_mono T hm))
      (reserve γ m) := by
  apply persist T e ht' hγ hγ' _ hm
  refine relax ?_ (center_step T e ht ht' (by linarith) (by linarith) hs)
  unfold reserve
  linarith [(R_recip n).1,R_step n]

end ToralAbC.Nested.Channel
