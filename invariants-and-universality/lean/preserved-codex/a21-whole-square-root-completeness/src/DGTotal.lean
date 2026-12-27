import DGStep

/-! All rows, including the terminal spare seen only in margins. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances) {n t : ℕ}

theorem edge (j k : Row T (n+1)) (h : allAt T e n (beta n))
    (hd : (actual T e n).away (code T (n+1) j) (code T (n+1) k)) :
    Replacement.Apart (angleAt T e (n+1)).q (Scale.R (n+1)) (beta (n+1))
      (twisted T e (n+1) j) (twisted T e (n+1) k) := by
  let B := actual T e n
  have hs := local_sep T e B.lastIx j k (from_all T e h _)
  erw [last_same,last_same] at hs
  rw [next_q,beta_step,expansion,expansion]
  exact B.margin_transfer (code T (n+1) j) (code T (n+1) k) B.lastIx
    (blocksAt T e n j) (blocksAt T e n k) (guard_R n) (guard_R (n+1))
    (many_copies T e n) (many_groups T e n) (prime_floor n) (beta_pos n)
    ((beta_small n).trans (by norm_num)) (beta_loss n) hd hs

theorem birth_margin (n : ℕ) : reserve (beta n/2) (n+1) ≤
    beta n*(7/8) - 1/(Scale.R n:ℝ) - 1/(Scale.R (n+1):ℝ) := by
  unfold reserve
  linarith [R_step n,beta_guard n,(R_recip n).1]

theorem central (j k : Row T (n+1)) (h : allAt T e n (beta n))
    (hd : changed T e n j k (Variable.rank T n+1) le_rfl) :
    Replacement.Apart (angleAt T e (n+1)).q (Scale.R (n+1)) (beta (n+1))
      (twisted T e (n+1) j) (twisted T e (n+1) k) := by
  intro o a p b hx hy ht hu
  have hh := pass T e j k le_rfl hd (beta_pos n) (by linarith [beta_small n])
    (fun i _ => from_all T e h i) hx hy (enough T e ht) (enough T e hu)
  rw [ite_eq_right (Nat.not_succ_le_self _)] at hh
  have hp : (64:ℝ) ≤ Scale.p (n+1) := by exact_mod_cast prime_floor n
  have he : beta (n+1) ≤ beta n/2 := by
    rw [beta_step]
    exact div_le_div_of_nonneg_left (beta_pos n).le (by norm_num) (by linarith)
  apply le_trans _ ((birth_margin n).trans hh.le)
  unfold reserve
  linarith [(R_recip (n+1)).1]

theorem first_scale : allAt T e 0 (1/8) := by
    intro j k hn o a p b hx hy ht hu
    have h₁ : o+a ≤ 1 := by rw [twisted] at hx; exact hx
    have h₂ : p+b ≤ 1 := by rw [twisted] at hy; exact hy
    have ha' : 1 ≤ a := Nat.pos_of_ne_zero fun h₀ => by
      rw [h₀,zero_mul] at ht; exact (angleAt T e 0).pos.not_ge ht
    have hb' : 1 ≤ b := Nat.pos_of_ne_zero fun h₀ => by
      rw [h₀,zero_mul] at hu; exact (angleAt T e 0).pos.not_ge hu
    rw [show o = 0 by omega,show p = 0 by omega,show a = 1 by omega,show b = 1 by omega,
      twisted,twisted]
    simp only [crop,List.drop_zero,List.take_succ_cons,List.take_zero]
    rw [singletons (fun he => hn ((finCongr Scale.initial).injective (Sum.inl.inj he)))]
    norm_num

theorem all_twisted (n : ℕ) : allAt T e n (beta n) := by
  induction n with
  | zero =>
    intro j k hn o a p b hx hy ht hu
    exact (le_trans (beta_small 0) (by norm_num : (1:ℝ)/16 ≤ 1/8)).trans
      (first_scale T e j k hn o a p b hx hy ht hu)
  | succ n ih =>
    intro j k hn
    let B := actual T e n
    rcases B.alternatives (code T (n+1) j) (code T (n+1) k) ((code T (n+1)).injective.ne hn)
      with ⟨i,hi⟩|h|h
    · exact central T e j k ih (fun he => hi (congrFun he i))
    · exact edge T e j k ih h
    · exact apart_flip (edge T e k j ih h)

end ToralAbC.Nested.DualGauge
