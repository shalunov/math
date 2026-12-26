import CohenBounds
import CohenUpper
import CohenNames

/-!
# Theorem 16.4.12. Exact spectrum in the Cohen model

Boundary-of-Universality.tex, `uni:mbg:spectrum`, lines 3792–3815 at
6fcbf322f7427c66d562949b1380a8b2cf5c36c9. Public Lean sources at
c8d7e682408dd48e43a24a49ef3981f61e7d7392.

Conditional on the indicated interpretation of §16.4.10. The count
of new subsets, the bounds on the number of hosts, and attainment are
proved here. Construction of the generic extension is outside this result.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace InvariantsUniversality.CohenSpectrum
open Cardinal

variable {a K : Cardinal.{u}} {p : ℕ} {C : GuestClass.{u}}

/-- Combine the bounds for any guest class containing the p-guests.
For the upper bound we count the ground names and then multiplication
tables. For the lower bound the omitted group has exactly ℵ₂ elements. -/
theorem least_large (E : CohenExtension K) (ha : ℵ₀ ≤ a) (hak : a ≤ K)
    (h : ℵ_ 2 ≤ a) (hp : Nat.Prime p)
    (incl : ∀ (S : Type u) [Group S], primeGuests p S → C S) :
    IsLeast {q | HostCount C a K q} (Order.succ K) := by
  have upper := table_upper (C := C) ha hak
  rw [E.two_power_eq (cof_at_K E.hK) h hak] at upper
  exact least_of_bounds upper fun _ => large_lower E.hK E.continuum h hp incl

/-- There are no unaccounted-for cardinals between the two branches. -/
theorem branch_cases (a : Cardinal.{u}) : a ≤ ℵ₁ ∨ ℵ_ 2 ≤ a := by
  rw [← succ_one_aleph, Order.succ_le_iff]
  exact le_or_gt a ℵ₁

/-- Both branches give the size of an actual smallest family. -/
theorem least_spectrum (E : CohenExtension K) (ha : ℵ₀ ≤ a) (hak : a ≤ K)
    (hp : Nat.Prime p)
    (incl : ∀ (S : Type u) [Group S], primeGuests p S → C S) :
    IsLeast {q | HostCount C a K q} (if a ≤ ℵ₁ then 1 else Order.succ K) := by
  split
  · exact least_small E.continuum ha ‹a ≤ ℵ₁› (incl _ (trivial_prime_guest hp))
  · exact least_large E ha hak ((branch_cases a).resolve_left ‹¬a ≤ ℵ₁›) hp incl

/-- `uni:mbg:spectrum` in the extension of §16.4.10. The first number
allows all guests. The second restricts guests only, for every prime p.
Both quantify over unrestricted abstract hosts of exact size K. -/
theorem printed_16412_exact_spectrum (E : CohenExtension K) :
    ∀ a : Cardinal.{u}, ℵ₀ ≤ a → a ≤ K →
      (a ≤ ℵ₁ → uAll a K = 1 ∧ ∀ p : ℕ, Nat.Prime p → uPrime p a K = 1) ∧
      (ℵ_ 2 ≤ a → uAll a K = Order.succ K ∧
        ∀ p : ℕ, Nat.Prime p → uPrime p a K = Order.succ K) := by
  intro a ha hak
  have both : uAll a K = (if a ≤ ℵ₁ then 1 else Order.succ K) ∧
      ∀ p : ℕ, Nat.Prime p → uPrime p a K = (if a ≤ ℵ₁ then 1 else Order.succ K) :=
    ⟨(least_spectrum (C := allGroups) E ha hak Nat.prime_two (fun _ _ _ => trivial)).csInf_eq,
     fun p hp => (least_spectrum (C := primeGuests p) E ha hak hp (fun _ _ h => h)).csInf_eq⟩
  constructor
  · intro h
    simpa only [ite_eq_left h] using both
  · intro h
    rw [← succ_one_aleph, Order.succ_le_iff] at h
    simpa only [ite_eq_right h.not_ge] using both

end InvariantsUniversality.CohenSpectrum
