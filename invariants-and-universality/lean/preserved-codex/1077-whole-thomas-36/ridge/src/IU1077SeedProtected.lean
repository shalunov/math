import IU1077PrimeFilling
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

/-- All sufficiently large odd prime fillings at the initial stage
have the original eligibility invariant. The primitive root is fixed
before the protection radius or the prime is chosen. -/
theorem initial_fills {u : Seed} (e : ¬ IsOfFinOrder (origin.π u)) :
    ∃ v : Seed, origin.π u ∈ zpowers (origin.π v) ∧
      ∀ R : ℕ, ∃ N : ℕ, ∀ b : ℕ, N < 2*b+1 → Nat.Prime (2*b+1) →
      let M := power origin u v b
      Eligible M ∧ keeps origin M (seedWords.ball R) ∧ PrimeAxes M (2*b+1) ∧
      orderOf (M.π u) = 2*b+1 ∧ Kazhdan M.Q ∧ Reached M ∧ Listed M := by
  obtain ⟨v,t,a,k,r⟩ := power_radius initial e
  obtain ⟨s,l⟩ := seed_axes e a
  refine ⟨v,k,?_⟩
  intro R
  obtain ⟨n,h⟩ := r R
  refine ⟨n+s,?_⟩
  intro b big hp
  obtain ⟨hi,ka,nt,or',pr⟩ := h b (by omega) hp
  obtain ⟨ax,δ,hh⟩ := l _ (by omega) hp
  let M := power origin u v b
  have nu : M.π u ≠ 1 := fun m => hp.ne_one (or'.symm.trans (orderOf_eq_one_iff.mpr m))
  have fu : IsOfFinOrder (M.π u) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_,hp.pos,by rw [← or']; exact pow_orderOf_eq_one _⟩
  have odd : Odd (2*b+1) := ⟨b,rfl⟩
  have ready : Eligible M := ⟨hi,mixed_icc ax odd hh nu fu nt,⟨δ,hh⟩,prime_finite ax hp,
    fun x nx fx => ⟨(congrArg Odd (ax x nx fx).1).mpr odd,fun _ c => prime_commute ax nx fx c⟩⟩
  have re : Reached M := .odd .start e ⟨1,by decide,by rw [pow_one]; exact k⟩ ready
  exact ⟨ready,pr,ax,or',ka,re,re.listed⟩

theorem no_initial_stop (R : ℕ) (u : Seed) : ¬ PowerStop origin R u := by
  rintro ⟨e,stop⟩
  obtain ⟨v,m,z⟩ := initial_fills e
  obtain ⟨N,k⟩ := z R
  obtain ⟨p,np,hp⟩ := Nat.exists_infinite_primes (N+3)
  obtain ⟨b,rfl⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨h,s,_⟩ := k b (by omega) hp
  exact stop v b ⟨1,by decide,by rw [pow_one]; exact m⟩ ⟨h,s⟩

theorem straight_fills (R : ℕ) :
    ¬ PowerStop origin R (Development.Straight.seedStep false) :=
  no_initial_stop R _

end
end IU1077.Cap.Filling
