module
public import EACTightSamples2A
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Theorem 2A. Consecutive tests for cyclotomic relations

For m terms, a progression with fixed step m! contains m exponents
coprime to the common order. A rational linear relation among roots
of unity is preserved at those exponents by irreducibility of the
cyclotomic polynomial over the rationals.
-/
@[expose] public section
noncomputable section
open Set Polynomial
namespace EAC.Theorem2A
variable {κ : Type} {N : ℕ}

theorem coprime_progression (m : ℕ) (hN : N ≠ 0) :
    ∃ a : ℕ, ∀ k < m, (a + m.factorial * k).Coprime N := by
  let D := m.factorial
  let s := N.primeFactors.filter (fun p => ¬p ∣ D)
  let P := ∏ p ∈ s, p
  refine ⟨P + D,fun k hk => Nat.Coprime.symm (Nat.coprime_of_dvd ?_)⟩
  intro p hp hpn h
  have he : p ∣ P + D * (k+1) := by
    rw [show P + D * (k+1) = P + D + D * k by ring]
    exact h
  by_cases hd : p ∣ D
  · have hh := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd (k+1))).mpr he
    obtain ⟨q,hq,hpq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun p => p)).mp hh
    obtain ⟨hq',hqd⟩ := Finset.mem_filter.mp hq
    have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hq').1).mp hpq
    exact hqd (heq ▸ hd)
  have hm : p ∈ s := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hN⟩,hd⟩
  have hv := (Nat.dvd_add_iff_right (Finset.dvd_prod_of_mem (fun p => p) hm)).mpr he
  exact hd (dvd_trans ((hp.dvd_mul.mp hv).resolve_left hd) (Nat.dvd_factorial (by omega) hk))

def TorsionNumber (z : ℂ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ z ^ n = 1

theorem common_power (s : Finset κ) {z : κ → ℂ} (hz : ∀ i ∈ s, TorsionNumber (z i)) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i ∈ s, z i ^ N = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨n,hn,he⟩ := hz a (Finset.mem_insert_self _ _)
    obtain ⟨m,hm,hf⟩ := ih (fun i hi => hz i (Finset.mem_insert_of_mem hi))
    refine ⟨n*m,mul_ne_zero hn hm,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · rw [pow_mul,he,one_pow]
    rw [Nat.mul_comm,pow_mul,hf _ h,one_pow]

theorem rational_power_relation (s : Finset κ) (c : κ → ℚ) {z : κ → ℂ}
    (hN : N ≠ 0) (hz : ∀ i ∈ s, z i ^ N = 1) {a : ℕ} (ha : a.Coprime N) :
    (∑ i ∈ s, (c i : ℂ) * z i ^ a) = 0 ↔ (∑ i ∈ s, (c i : ℂ) * z i) = 0 := by
  classical
  let : NeZero N := ⟨hN⟩
  let : NeZero (N : ℚ) := ⟨by exact_mod_cast hN⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  have hh (i : κ) : ∃ j : ℕ, i ∈ s → ζ ^ j = z i := by
    by_cases hi : i ∈ s
    · obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one (hz i hi)
      exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose d hd using hh
  let p : ℚ[X] := ∑ i ∈ s, C (c i) * X ^ d i
  have hev (r : ℕ) : aeval (ζ^r) p = ∑ i ∈ s, (c i : ℂ) * z i ^ r := by
    simp only [p,map_sum,map_mul,aeval_C,map_pow,aeval_X,eq_ratCast]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← pow_mul,Nat.mul_comm,pow_mul,hd i hi]
  have hroot (r : ℕ) (hr : r.Coprime N) : aeval (ζ^r) p = 0 ↔ cyclotomic N ℚ ∣ p := by
    rw [(hζ.pow_of_coprime r hr).minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hN))]
    exact ⟨minpoly.dvd _ _,fun h => aeval_eq_zero_of_dvd_aeval_eq_zero h (minpoly.aeval _ _)⟩
  have h1 := hroot 1 (Nat.coprime_one_left _)
  rw [hev] at h1
  simp only [pow_one] at h1
  rw [← hev a,hroot a ha,h1]

end EAC.Theorem2A
end
