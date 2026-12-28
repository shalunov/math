import IU1077ProtectedPower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
open scoped Pointwise
variable {L : Stage} (h : Eligible L)

variable {u v : Seed} (e : ¬ IsOfFinOrder (L.π u)) (f : zpowers (L.π v) = axisGroup (L.π u))

include e f

theorem prime_order {p : ℕ} (hp : Nat.Prime p) {n : ℕ}
    (hu : u ∈ seedWords.ball n) (keep : keeps L (L.odd u v p) (seedWords.ball n)) :
    orderOf ((L.odd u v p).π u) = p := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have mem : L.π u ∈ zpowers (L.π v) := by rw [f]; exact (along _).property
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp mem
  apply orderOf_eq_prime
  · rw [← map_pow,next_kernel u v e,map_pow,← hk,← zpow_natCast (L.π v ^ k) p,
      ← zpow_mul,mul_comm k,zpow_mul,zpow_natCast]
    exact zpow_mem (subset_normalClosure (mem_singleton _)) _
  intro he
  have h1 : (1 : Seed) ∈ seedWords.ball n :=
    seedWords.mono (Nat.zero_le _) (by rw [Alphabet.ball,pow_zero]; exact Set.mem_one.mpr rfl)
  have eq := keep _ hu _ h1 (he.trans (map_one _).symm)
  rw [map_one] at eq
  exact e (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,by rw [pow_one,eq]⟩)

include h in
theorem eventual_prime (R : ℕ) :
    ∃ N : ℕ, ∀ p, N < p → Nat.Prime p →
      keeps L (L.odd u v p) (seedWords.ball R) ∧ orderOf ((L.odd u v p).π u) = p := by
  obtain ⟨m,hm⟩ := seedWords.exhaust u
  obtain ⟨N,t⟩ := protected_power h e f (m+R)
  exact ⟨N,fun p l hp => ⟨fun _ hx _ hy => t _ l _
    (seedWords.mono (Nat.le_add_left ..) hx) _ (seedWords.mono (Nat.le_add_left ..) hy),
    prime_order e f hp (seedWords.mono (Nat.le_add_right ..) hm) (t _ l)⟩⟩

end
end IU1077.Cap.Filling
