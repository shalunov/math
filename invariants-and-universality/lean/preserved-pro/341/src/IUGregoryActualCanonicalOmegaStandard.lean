import IUGregoryActualCanonicalRawMembershipWFPart
import Mathlib.Data.Nat.Basic

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment
def OmegaStandard (E : ℕ → ℕ → Bool) (nums : ℕ → ℕ) (ω : ℕ) : Prop :=
  (∀ a, E a (nums 0) = false) ∧
  (∀ n a, E a (nums (n+1)) = true ↔ E a (nums n) = true ∨ a = nums n) ∧
  (∀ a, E a ω = true ↔ ∃ n, a=nums n)

theorem OmegaStandard.member_nat_iff {E : ℕ → ℕ → Bool} {nums : ℕ → ℕ} {ω n a : ℕ}
    (h : OmegaStandard E nums ω) :
    rawMem E a (nums n) ↔ ∃ j<n, a=nums j := by
  induction n with
  | zero =>
    simp [rawMem,h.1 a]
  | succ n ih =>
    rw [rawMem,h.2.1 n a]
    suffices (rawMem E a (nums n) ∨ a = nums n) ↔ ∃ j < n+1, a = nums j by exact this
    rw [ih]
    constructor
    · rintro (⟨j,hj,he⟩ | e)
      · exact ⟨j,Nat.lt_succ_of_lt hj,he⟩
      · exact ⟨n,Nat.lt_succ_self n,e⟩
    · rintro ⟨j,hj,he⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl|he'
      · exact Or.inl ⟨j,hl,he⟩
      · exact Or.inr (he' ▸ he)

theorem OmegaStandard.nat_injective {E : ℕ → ℕ → Bool} {nums : ℕ → ℕ} {ω : ℕ}
    (h : OmegaStandard E nums ω) : Injective nums := by
  have hd (n : ℕ) : ∀ m<n, nums m ≠ nums n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m hm e
      have he : rawMem E (nums m) (nums n) := h.member_nat_iff.mpr ⟨m,hm,rfl⟩
      rw [← e] at he
      obtain ⟨j,hj,hej⟩ := h.member_nat_iff.mp he
      exact ih m hm j hj hej.symm
  intro i j hEq
  rcases lt_trichotomy i j with h₁|h₂|h₃
  · exact (hd j i h₁ hEq).elim
  · exact h₂
  · exact (hd i j h₃ hEq.symm).elim

theorem OmegaStandard.nat_accessible {E : ℕ → ℕ → Bool} {nums : ℕ → ℕ} {ω : ℕ}
    (h : OmegaStandard E nums ω) (n : ℕ) : Acc (rawMem E) (nums n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine Acc.intro _ (fun a ha => ?_)
    obtain ⟨m,hm,rfl⟩ := h.member_nat_iff.mp ha
    exact ih m hm

theorem OmegaStandard.omega_accessible {E : ℕ → ℕ → Bool} {nums : ℕ → ℕ} {ω : ℕ}
    (h : OmegaStandard E nums ω) : Acc (rawMem E) ω := by
  refine Acc.intro _ (fun a ha => ?_)
  obtain ⟨n,rfl⟩ := (h.2.2 a).mp ha
  exact h.nat_accessible n

end InvariantsUniversality.GregoryFragment
