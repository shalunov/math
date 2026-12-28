import IU1077InfinitePower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {u v : Seed} (e : ¬ IsOfFinOrder (L.π u)) (f : zpowers (L.π v) = axisGroup (L.π u))
include h e f in
theorem infinite_fills :
    ∃ (t : Seed) (N : ℕ), ∀ n, N < n →
      ¬ IsOfFinOrder ((L.odd u v n).π t) ∧ Infinite (L.odd u v n).Q := by
  obtain ⟨y,N,hy⟩ := survives_powers h e f
  obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective L.N y
  refine ⟨t,N,?_⟩
  intro n hn
  have tord : ¬ IsOfFinOrder ((L.odd u v n).π t) := by
    intro hf
    obtain ⟨i,hi,hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
    rw [← map_pow,next_kernel u v e,map_pow] at hpow
    exact hy n hn i hi hpow
  exact ⟨tord,Infinite.of_injective _ (injective_pow_iff_not_isOfFinOrder.mpr tord)⟩

include h e in
/-- A fixed root and a fixed escaping word work for all finite radii.
All sufficiently large odd primes work at each prescribed radius. -/
theorem power_radius :
    ∃ v t : Seed, zpowers (L.π v) = axisGroup (L.π u) ∧
      L.π u ∈ zpowers (L.π v) ∧
      ∀ R : ℕ, ∃ N : ℕ, ∀ b : ℕ, N < 2*b+1 → Nat.Prime (2*b+1) →
      let M := power L u v b
      Infinite M.Q ∧ Kazhdan M.Q ∧ ¬ IsOfFinOrder (M.π t) ∧
      orderOf (M.π u) = 2*b+1 ∧ keeps L M (seedWords.ball R) := by
  obtain ⟨w,eq,_⟩ := primitive h e
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective L.N w
  have eq' : zpowers (L.π v) = axisGroup (L.π u) := eq
  obtain ⟨t,N,hN⟩ := infinite_fills h e eq'
  refine ⟨v,t,eq',by rw [eq']; exact (along _).property,?_⟩
  intro R
  obtain ⟨k,hk⟩ := eventual_prime h e eq' R
  refine ⟨N+k,?_⟩
  intro b hb hp
  obtain ⟨ht,hi⟩ := hN (2*b+1) (by omega)
  obtain ⟨keep,ord⟩ := hk (2*b+1) (by omega) hp
  exact ⟨hi,stage_property _,ht,ord,keep⟩

theorem seed_power_radius :
    ∃ v t : Seed, zpowers (origin.π v) = axisGroup (origin.π testWord) ∧
      origin.π testWord ∈ zpowers (origin.π v) ∧
      ∀ R bound : ℕ, ∃ b : ℕ, let M := power origin testWord v b
        bound < 2*b+1 ∧ Nat.Prime (2*b+1) ∧ Infinite M.Q ∧ Kazhdan M.Q ∧
        ¬ IsOfFinOrder (M.π t) ∧ orderOf (M.π testWord) = 2*b+1 ∧
        keeps origin M (seedWords.ball R) := by
  obtain ⟨v,t,w,k,a⟩ := power_radius initial first_infinite
  refine ⟨v,t,w,k,?_⟩
  intro R B
  obtain ⟨N,u⟩ := a R
  obtain ⟨p,np,hp⟩ := Nat.exists_infinite_primes (N+B+3)
  obtain ⟨b,rfl⟩ := hp.odd_of_ne_two (by omega)
  exact ⟨b,by omega,hp,u b (by omega) hp⟩

end
end IU1077.Cap.Filling
