import CHPersistent

/-! Unconditional all-depth physical separation for the first
quotient. In particular test the original obstruction on exactly
the same pairs at arbitrarily late stages. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

theorem singletons {A : Type} {x y : A} (h : x ≠ y) :
    fbar [x] [y] = 1 := by
  obtain ⟨M⟩ := attained [x] [y]
  have hn : best [x] [y] = 0 := by
    by_contra! hp
    have he := M.letters ⟨0,Nat.pos_of_ne_zero hp⟩
    have hf (z : A) (i : Fin [z].length) : [z].get i = z := by
      simp
    rw [hf,hf] at he
    exact h he
  simp [fbar,hn]

variable (T : Trees) (e : Tolerances)

theorem initial_bound : allRows T e 0 (1/8) := by
  intro j k h o a p b hx hy ha hb
  have h₁ : o+a ≤ 1 := by rw [decorated] at hx; exact hx
  have h₂ : p+b ≤ 1 := by rw [decorated] at hy; exact hy
  have ha' : 1 ≤ a := Nat.pos_of_ne_zero fun h₀ => by
    rw [h₀,zero_mul] at ha; exact (θ T e 0).pos.not_ge ha
  have hb' : 1 ≤ b := Nat.pos_of_ne_zero fun h₀ => by
    rw [h₀,zero_mul] at hb; exact (θ T e 0).pos.not_ge hb
  rw [show o = 0 by omega,show p = 0 by omega,show a = 1 by omega,show b = 1 by omega,
    decorated,decorated]
  simp only [crop,List.drop_zero,List.take_succ_cons,List.take_zero]
  rw [singletons (fun he => h ((finCongr Scale.initial).injective (Sum.inl.inj he)))]
  norm_num

theorem first_quotient (n : ℕ) : distinctAt T e (level_one T n) (1/16) := by
  have hs : allRows T e 0 (2*(1/16)) := by
    rw [show (2:ℝ)*(1/16) = 1/8 by norm_num]; exact initial_bound T e
  have he : 4*(1/(Scale.R 0:ℝ)) ≤ 1/16 := by linarith [(R_recip 0).2]
  refine relax ?_ (after_birth T e (n:=0) (t:=1) (m:=n+1)
    (Nat.succ_le_succ (Nat.zero_le _)) (level_one T 0) (by norm_num) le_rfl he hs (Nat.succ_pos n))
  unfold reserve
  linarith [(R_recip (n+1)).1]

theorem physical_probe (n : ℕ) (i : Fin (n+1)) :
    Replacement.Apart (θ T e (n+1)).q (Scale.R (n+1)) (1/16)
      (decorated T e (n+1) (origin T n)) (decorated T e (n+1) (probe T n i)) :=
  first_quotient T e n _ _ (distinct_level T n (level_one T n) i)

theorem stress_test (n : ℕ) (hn : 16 < n+1) :
    ∃ i : Fin (n+1),
      (∀ g, move T (level_one T n) g (π T (level_one T n) (origin T n)) ≠
        π T (level_one T n) (probe T n i)) ∧
      fbar (Variable.name T e true (n+1) (origin T n))
        (Variable.name T e true (n+1) (probe T n i)) < 1/16 ∧
      Replacement.Apart (θ T e (n+1)).q (Scale.R (n+1)) (1/16)
        (decorated T e (n+1) (origin T n)) (decorated T e (n+1) (probe T n i)) := by
  obtain ⟨i,_,ha,hb,_⟩ := counterexample_test T e n
  have ht : (16:ℝ) < ↑(n+1) := by exact_mod_cast hn
  exact ⟨i,ha,hb.trans_lt (one_div_lt_one_div_of_lt (by norm_num) ht),physical_probe T e n i⟩

end ToralAbC.Nested.Channel
