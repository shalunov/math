import IU11121Levels

/-! Arithmetic justification for the cut presentation of the two tree
forcings. First clear denominators simultaneously at each finite depth.
Then replace the real-valued test by integer subsolutions. -/
open Finset
namespace IU11121.Measured
noncomputable section
variable {d : Kind} {k : ℕ}

def factor (d : Kind) (k : ℕ) := (Fintype.card (Word d k)).factorial

theorem scale_step (t : Creature d k) (r : Word d k → ℝ) (b : ℕ)
    (h : ∀ w, ∃ z : ℕ, (z : ℝ) = b * r w) :
    ∃ n : ℕ, (n : ℝ) = ((factor d k * b : ℕ) : ℝ) * F t r := by
  choose a ha using h
  obtain ⟨g,_,eq⟩ := exists_mem_eq_inf' (checking t) (average t r)
  obtain ⟨q,hq⟩ := Nat.dvd_factorial (card_pos.mpr (inhabited_mask g)) (card_le_univ (completions g))
  have pos : (0 : ℝ) < (completions g).card := Nat.cast_pos.mpr (card_pos.mpr (inhabited_mask g))
  refine ⟨q * ∑ w ∈ completions g ∩ t.pos, a w,?_⟩
  rw [F,eq,average,factor,hq,Nat.cast_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_mul]
  simp only [ha,← Finset.mul_sum]
  rw [← mul_div_assoc,eq_div_iff pos.ne']
  simp only [mul_left_comm,mul_comm,mul_assoc]

variable (T : Tree d)
def trunc (L : ℕ) (s : Node d) := cut T ∅ (L - s.length) s

theorem trunc_step {L : ℕ} {s : Node d} (ls : s.length < L) :
    trunc T L s = F (T.creature s) (fun w => trunc T L (next s w)) := by
  unfold trunc
  have eq : L - s.length = L - (s.length + 1) + 1 := by omega
  rw [eq,cut,ite_eq_right (Set.notMem_empty s)]
  simp only [next,List.length_append,List.length_cons,List.length_nil]

theorem common_base (L k : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ s : Node d, L ≤ s.length + k →
      ∃ n : ℕ, (n : ℝ) = b * trunc T L s := by
  induction k with
  | zero =>
    refine ⟨1,Nat.zero_lt_one,fun s hs => ⟨1,?_⟩⟩
    simp [trunc,Nat.sub_eq_zero_of_le (show L ≤ s.length from hs),cut]
  | succ k ih =>
    obtain ⟨b,hb,u⟩ := ih
    refine ⟨factor d (L-(k+1)) * b,Nat.mul_pos (Nat.factorial_pos _) hb,?_⟩
    intro s hs
    by_cases enough : L ≤ s.length + k
    · obtain ⟨a,eq⟩ := u _ enough
      exact ⟨factor d (L-(k+1)) * a,by rw [Nat.cast_mul,Nat.cast_mul,eq,mul_assoc]⟩
    · rw [show L-(k+1) = s.length from by omega,trunc_step T (by omega)]
      apply scale_step
      exact fun w => u _ (by simp [next]; omega)

def Local (W : Node d → ℕ) (s : Node d) :=
  ∀ g ∈ checks (T.creature s), W s * (completions g).card ≤
    ∑ w ∈ completions g ∩ (T.creature s).pos, W (next s w)

def IntegralPositive : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ L, ∃ (W : Node d → ℕ) (b : ℕ), 0 < b ∧ b ≤ m * W T.root ∧
    (∀ s ∈ T.nodes, W s ≤ b) ∧ ∀ s ∈ T.nodes, s.length < L → Local T W s


theorem local_exact (L : ℕ) (W : Node d → ℕ) (b : ℕ)
    (exactW : ∀ s, (W s : ℝ) = b * trunc T L s) (s : Node d) (small : s.length < L) :
    Local T W s := by
  intro g hg
  have pos : (0 : ℝ) < (completions g).card := Nat.cast_pos.mpr (card_pos.mpr (inhabited_mask g))
  have e := inf'_le (average (T.creature s) (fun w => trunc T L (next s w))) hg
  rw [average] at e
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_sum]
  simp only [exactW,← Finset.mul_sum]
  rw [trunc_step T small,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ pos).mp e) (Nat.cast_nonneg b)

theorem subsolution (L : ℕ) (W : Node d → ℕ) (b : ℕ)
    (upper : ∀ s ∈ T.nodes, W s ≤ b)
    (bound : ∀ s ∈ T.nodes, s.length < L → Local T W s)
    (n : ℕ) (s : Node d) (mem : s ∈ T.nodes) (ls : L ≤ s.length + n) :
    (W s : ℝ) ≤ b * trunc T L s := by
  induction n generalizing s with
  | zero =>
    simpa only [trunc,Nat.sub_eq_zero_of_le (show L ≤ s.length from ls),cut,mul_one] using
      (Nat.cast_le (α := ℝ)).mpr (upper s mem)
  | succ n ih =>
    by_cases small : s.length < L
    · rw [trunc_step T small]
      obtain ⟨g,hg,eq⟩ := exists_mem_eq_inf' (checking (T.creature s))
        (average (T.creature s) fun w => trunc T L (next s w))
      have pos : (0 : ℝ) < (completions g).card := Nat.cast_pos.mpr (card_pos.mpr (inhabited_mask g))
      rw [F,eq,average,← mul_div_assoc,le_div_iff₀ pos,Finset.mul_sum]
      have h := (Nat.cast_le (α := ℝ)).mpr (bound s mem small g hg)
      rw [Nat.cast_mul,Nat.cast_sum] at h
      apply h.trans
      apply sum_le_sum
      intro w hw
      exact ih _ ((T.succ _ mem _).mpr (mem_inter.mp hw).2) (by simp [next]; omega)
    · simpa only [trunc,Nat.sub_eq_zero_of_le (le_of_not_gt small),cut,mul_one] using
        (Nat.cast_le (α := ℝ)).mpr (upper s mem)

theorem integral_iff : IntegralPositive T ↔ Positive T := by
  rw [positive_iff]
  constructor
  · rintro ⟨m,hm,p⟩
    have pm : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    refine ⟨1 / m,one_div_pos.mpr pm,?_⟩
    intro n
    obtain ⟨W,b,hb,root,upper,bound⟩ := p (n + T.root.length)
    have h := subsolution T _ _ _ upper bound n T.root T.rooted (Nat.add_comm _ _).le
    rw [trunc,Nat.add_sub_cancel] at h
    have h' := (Nat.cast_le (α := ℝ)).mpr root
    rw [Nat.cast_mul] at h'
    rw [div_le_iff₀ pm]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hb : 0 < (b : ℝ))
    rw [mul_one,mul_comm _ (m : ℝ),mul_left_comm]
    exact h'.trans (mul_le_mul_of_nonneg_left h pm.le)
  · rintro ⟨ε,hε,p⟩
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
    refine ⟨m+1,Nat.succ_pos m,?_⟩
    intro L
    obtain ⟨b,hb,e⟩ := common_base T L L
    choose W hW using fun s => e s (Nat.le_add_left L _)
    refine ⟨W,b,hb,?_,?_,fun s _ => local_exact T L W b hW s⟩
    · apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_mul,hW,Nat.cast_add,Nat.cast_one,mul_left_comm]
      apply le_mul_of_one_le_right (Nat.cast_nonneg _)
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < (m : ℝ)+1)).mp (hm.le.trans (p _))
    · intro s _
      apply (Nat.cast_le (α := ℝ)).mp
      rw [hW]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (cut_bounds _ _ _ _).2

#print axioms integral_iff
end
end IU11121.Measured

