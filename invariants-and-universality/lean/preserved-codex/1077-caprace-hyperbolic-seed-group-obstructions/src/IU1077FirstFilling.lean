import IU1077FiniteFilling
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Development Function Subgroup Set

/-- A specific genuine infinite-order word at the first stage. -/
abbrev testWord := Straight.seedStep false

theorem first_infinite : ¬ IsOfFinOrder (origin.π testWord) := by
  intro h
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have v : testWord ^ n = testWord ^ (0 : ℕ) := origin_inj (by rw [pow_zero,map_pow,e,map_one])
  exact hn.ne' (Straight.unbounded false v)

def testRadius (r : ℕ) := (r+1) * seedWords.d 1 testWord

theorem protected_order {r : ℕ} {L : Stage} (hel : Eligible L)
    (keep : keeps origin L (seedWords.ball (testRadius r))) (fin : IsOfFinOrder (L.π testWord)) :
    r + 1 < orderOf (L.π testWord) ∧ Nat.Prime (orderOf (L.π testWord)) := by
  let n := orderOf (L.π testWord)
  have small (i : ℕ) (h : i ≤ r+1) : testWord^i ∈ seedWords.ball (testRadius r) := by
    have t := seedWords.d_le.mp ((Radial.word_pow testWord i).trans (Nat.mul_le_mul_right _ h))
    simp only [inv_one,one_mul] at t
    exact t
  have gt : r+1 < n := by
    by_contra! hn
    have e : L.π (testWord^n) = L.π (testWord^0) := by
      rw [pow_zero,map_one,map_pow]; exact pow_orderOf_eq_one _
    have eq := origin_inj (keep _ (small n hn) _ (small 0 (Nat.zero_le _)) e)
    exact fin.orderOf_pos.ne' (Straight.unbounded false eq)
  have h := hel.finite_control _ fin.finite_zpowers
  rw [Nat.card_zpowers] at h
  exact ⟨gt,h.resolve_left (show n ≠ 1 by omega)⟩

/-- Even just the first word request calls for unbounded finite prime
orders in actual infinite hyperbolic quotients of the fixed seed. -/
theorem first_filling (r : ℕ) :
    PowerStop origin (testRadius r) testWord ∨
      ∃ (w : Seed) (b : ℕ), let M := power origin testWord w b
        (∃ k : ℕ, 0 < k ∧ (origin.π testWord)^k ∈ zpowers (origin.π w)) ∧
        Listed M ∧ Reached M ∧ Eligible M ∧ Kazhdan M.Q ∧
        keeps origin M (seedWords.ball (testRadius r)) ∧
        r + 1 < orderOf (M.π testWord) ∧ Nat.Prime (orderOf (M.π testWord)) := by
  by_cases h : PowerStop origin (testRadius r) testWord
  · exact .inl h
  have e : ∃ (w : Seed) (b : ℕ), (∃ k : ℕ, 0 < k ∧
      (origin.π testWord)^k ∈ zpowers (origin.π w)) ∧ Eligible (power origin testWord w b) ∧
      keeps origin (power origin testWord w b) (seedWords.ball (testRadius r)) := by
    by_contra bad
    exact h ⟨first_infinite,fun w b root good => bad ⟨w,b,root,good⟩⟩
  obtain ⟨w,b,root,hel,keep⟩ := e
  have a := Reached.odd .start first_infinite root hel
  exact .inr ⟨w,b,root,a.listed,a,hel,stage_property _,keep,protected_order hel keep
    (origin.odd_torsion testWord w (2*b+1) (Nat.succ_pos _) (fun _ => root))⟩

end
end IU1077.Cap.Filling
