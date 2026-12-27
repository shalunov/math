import CHBeta

/-! Persistent strict bar-f separation after each genuine birth.
The integer guards here use Scale.R, on the decorated q-length words. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
variable (T : Trees) (e : Tolerances)

def marginAt (T : Trees) (t : ℕ) := beta (born T (t+1)-1)/2

theorem margin_pos (t : ℕ) : 0 < marginAt T t := half_pos (beta_pos _)

theorem persistence (t n : ℕ) (h : t+1 ≤ Variable.rank T n) :
    distinctAt T e h (reserve (marginAt T t) n) := by
  obtain ⟨m,hm,ht,ht'⟩ := birth_step T t
  have hn : m+1 ≤ n := hm ▸ (born_iff T (t+1) n).mpr h
  have hs : marginAt T t = beta m/2 := by rw [marginAt,hm,Nat.add_sub_cancel]
  have ha : allRows T e m (2*marginAt T t) := by
    rw [hs,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact all_rows T e m
  have hb : marginAt T t ≤ 1/16 := by rw [hs]; linarith [beta_small m]
  have hd : 4*(1/(Scale.R m:ℝ)) ≤ marginAt T t := by rw [hs]; linarith [beta_guard m]
  exact after_birth T e (show t+1 ≤ Variable.rank T m+1 by omega) ht'.ge
    (margin_pos T t) hb hd ha hn

theorem separated (t n : ℕ) (h : t+1 ≤ Variable.rank T n) (j k : Row T n)
    (hne : π T h j ≠ π T h k)
    (o a p b : ℕ) (ho : o+a ≤ (θ T e n).q) (hp : p+b ≤ (θ T e n).q)
    (ha : (θ T e n).q ≤ a*Scale.R n) (hb : (θ T e n).q ≤ b*Scale.R n) :
    marginAt T t < fbar (crop (decorated T e n j) o a) (crop (decorated T e n k) p b) := by
  have hc := persistence T e t n h j k hne o a p b
    (ho.trans_eq (decorated_size T e n j).symm)
    (hp.trans_eq (decorated_size T e n k).symm) ha hb
  exact lt_of_lt_of_le (by unfold reserve; linarith [(R_recip n).1]) hc

theorem persistent_separation (t : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ n ≥ born T (t+1), ∀ h : t+1 ≤ Variable.rank T n,
      ∀ j k : Row T n, π T h j ≠ π T h k →
      ∀ o a p b : ℕ, o+a ≤ (θ T e n).q → p+b ≤ (θ T e n).q →
      (θ T e n).q ≤ a*Scale.R n → (θ T e n).q ≤ b*Scale.R n →
      α < fbar (crop (decorated T e n j) o a) (crop (decorated T e n k) p b) :=
  ⟨marginAt T t,margin_pos T t,fun n _ h => separated T e t n h⟩

end ToralAbC.Nested.Channel
