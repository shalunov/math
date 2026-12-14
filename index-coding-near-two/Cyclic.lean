module

public import Windows

/-! A polymatroid converse for finite zero-error index coding. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 860000
noncomputable section
namespace Index
open Real Finset
open scoped Classical
variable {I J : Type*} [DecidableEq I] {G : Graph I} {R : ℝ}

variable {i j k : I}

namespace Windows
variable {d v n : ℕ}

lemma interpolate (D : ℕ → ℝ) (hc : ∀ i, D (i+2) + D i ≤ D (i+1) + D (i+1))
    (hv : v ≤ d) : (v:ℝ) * (D (d+1) - D 1) ≤ (d:ℝ) * (D (v+1) - D 1) := by
  let slope (i : ℕ) := D (i+2) - D (i+1)
  have hm : Antitone slope := antitone_nat_of_succ_le (by
    intro i
    unfold slope
    linarith [hc (i+1)])
  have hs : ∀ k : ℕ, k ≤ v → (k:ℝ)*slope v ≤ D (k+1) - D 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hu := Nat.le_of_succ_le hk
      push_cast
      linarith [ih hu,show slope v ≤ D (k+2) - D (k+1) from hm hu]
  have hu : D (d+1) - D (v+1) ≤ ((d:ℝ) - v) * slope v := by
    induction d,hv using Nat.le_induction with
    | base => simp
    | succ d hd ih =>
      push_cast
      linarith [show D (d+2) - D (d+1) ≤ slope v from hm hd]
  linarith [mul_le_mul_of_nonneg_left (hs v le_rfl) (sub_nonneg.mpr
    (show (v:ℝ) ≤ d by exact_mod_cast hv)),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) v)]

theorem lower (h : Resource G R) (p : ℕ → I)
    (hd : 0 < d) (hv : v ≤ d) (hn : 0 < n)
    (hper : ∀ i, p (i+n) = p i)
    (sep : ∀ i j, j ≤ v → Missing G (p i) (p (i+d+j)))
    {C : ℝ} (cost : ∀ s : Finset I, (∀ x ∈ s, ∃ i, x = p i) → h.val s ≤ C) :
    (2:ℝ)*d + v ≤ d * C := by
  have h₁ : total p h n 1 = n := by
    simp [total,block,h.singleton]
  have h₂ : (n:ℝ)*2 ≤ total p h n (d+1) := by
    have he (i : ℕ) : 2 ≤ h.val (block p i (d+1)) := by
      have hx := sep i 0 (Nat.zero_le _)
      rw [← h.pair hx.1 hx.2]
      apply h.mono
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨contains p i (j:=0) (by omega),contains p i (j:=d) (by omega)⟩
    simpa only [sum_const,card_range,nsmul_eq_mul,total] using
      sum_le_sum (s:=range n) (fun i _ => he i)
  have h₃ : total p h n (v+1) + n ≤ (n:ℝ)*C := by
    have hu (i : ℕ) : h.val (block p (d+i) (v+1)) + 1 ≤ C := by
      have hx : ∀ x ∈ block p (d+i) (v+1), Missing G (p i) x := by
        intro x h
        obtain ⟨j,hj,rfl⟩ := members p _ h
        rw [Nat.add_comm d i]
        exact sep i j (Nat.le_of_lt_succ hj)
      rw [← h.isolated (i:=p i) (fun hm => (hx _ hm).1 rfl) (fun x ht => (hx x ht).2)]
      apply cost
      intro x h
      rcases mem_insert.mp h with hx|hx
      · exact ⟨i,hx⟩
      · obtain ⟨j,_,he⟩ := members p _ hx
        exact ⟨_,he⟩
    have hS := sum_le_sum (s:=range n) (fun i _ => hu i)
    rw [sum_add_distrib,shifted p h hper] at hS
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using hS
  have hi := interpolate _ (concave p h hper) hv
  rw [h₁] at hi
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) v),
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) d)]

end Windows
end Index
