module
public import CoordinateAdaptedPrimeBasisExact
public import CoordinateCyclicArrayExact

@[expose] public section
universe u v

namespace InvariantsUniversality.Coordinates
open scoped Classical BigOperators DirectSum
open InvariantsUniversality.LevelDivision IU.Root.Ch17.JointGroups
noncomputable section

namespace AdaptedPrimeLift
variable {A : Type u} [AddCommGroup A] {p : ℕ} [Fact p.Prime] (b : AdaptedPrimeLift A p)

abbrev OrderSum := CyclicSum (fun i : b.index => p^(b.degree i))

def hom : b.OrderSum →+ A := cyclicAssemble b.lift b.killed

theorem hom_pack (c : b.index →₀ ℤ) :
    b.hom (cyclicPack (fun i : b.index => p^(b.degree i)) c) = assemble b.lift c :=
  cyclicAssemble_pack b.lift b.killed c

theorem hom_repr (c : b.index →₀ ℤ) :
    b.basis.repr (quotientMod A p (b.hom (cyclicPack (fun i : b.index => p^(b.degree i)) c))) =
      integerResidues b.index p c := by
  rw [hom_pack]
  exact prime_basis_comparison b.basis b.lift b.lifted c

theorem high_coefficient_dvd (c : b.index →₀ ℤ) (t : A) {r k : ℕ} (h : r < k)
    (he : p^r • assemble b.lift c = p^k • t) (i : b.index) (hi : r < b.degree i) :
    (p : ℤ) ∣ c i := by
  let z := assemble b.lift c - p^(k-r) • t
  have hz : p^r • z = 0 := by
    change p^r • (assemble b.lift c - p^(k-r) • t) = 0
    rw [nsmul_sub, he, ← mul_smul, ← pow_add, Nat.add_sub_of_le h.le, sub_self]
  have hq : quotientMod A p z = quotientMod A p (assemble b.lift c) := by
    change quotientMod A p (assemble b.lift c - p^(k-r) • t) = _
    have hd : p ∣ p^(k-r) := (pow_one p).symm.dvd.trans
      (pow_dvd_pow p (Nat.succ_le_iff.mpr (Nat.sub_pos_of_lt h)))
    obtain ⟨m,hm⟩ := hd
    rw [map_sub, map_nsmul, hm, Nat.mul_comm, mul_smul, quotientMod_killed, nsmul_zero, sub_zero]
  have hzero := b.higher r z i hz hi
  rw [hq, prime_basis_comparison b.basis b.lift b.lifted, integerResidues_apply] at hzero
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c i) p).mp hzero

def divideHigh (r : ℕ) (c : b.index →₀ ℤ) : b.index →₀ ℤ :=
  (c.mapRange (fun z => z / (p : ℤ)) (Int.zero_ediv _)).filter (fun i => r < b.degree i)

theorem cyclic_mul_int {n m : ℕ} (a : ℤ) :
    m • (a : IntCyclic n) = (((m : ℤ) * a : ℤ) : IntCyclic n) := by
  rw [← QuotientAddGroup.mk_nsmul]
  rfl

theorem divideHigh_preserves (c : b.index →₀ ℤ) (t : A) {r k : ℕ} (h : r < k)
    (he : p^r • assemble b.lift c = p^k • t) :
    p^(r+1) • cyclicPack (fun i : b.index => p^(b.degree i)) (b.divideHigh r c) =
      p^r • cyclicPack (fun i : b.index => p^(b.degree i)) c := by
  ext i
  simp only [cyclicSum_nsmul_apply, cyclicPack_apply]
  by_cases hi : r < b.degree i
  · have hp := b.high_coefficient_dvd c t h he i hi
    have hh : (p : ℤ) * b.divideHigh r c i = c i := by
      simp only [divideHigh, Finsupp.filter_apply, hi, ite_eq_left, Finsupp.mapRange_apply]
      exact (mul_comm _ _).trans (Int.ediv_mul_cancel hp)
    rw [pow_succ, mul_smul, cyclic_mul_int, hh]
  · have hle : b.degree i ≤ r := Nat.le_of_not_gt hi
    have hd := pow_dvd_pow p hle
    have hkill (x : IntCyclic (p ^ b.degree i)) : p^r • x = 0 := by
      obtain ⟨s,hs⟩ := hd
      rw [hs, Nat.mul_comm, mul_smul, cyclicCoeff_killed, nsmul_zero]
    rw [hkill, pow_succ, mul_smul, hkill]

theorem extractPower_aux (t : A) (n r : ℕ) (c : b.index →₀ ℤ)
    (he : p^r • assemble b.lift c = p^(r+n) • t) :
    ∃ x : b.OrderSum, p^(r+n) • x =
      p^r • cyclicPack (fun i : b.index => p^(b.degree i)) c := by
  induction n generalizing r c with
  | zero => exact ⟨cyclicPack _ c,rfl⟩
  | succ n ih =>
    have hlt : r < r + (n+1) := by omega
    have hh := b.divideHigh_preserves c t hlt he
    have hn : r+1+n = r+(n+1) := by omega
    have h' : p^(r+1) • assemble b.lift (b.divideHigh r c) = p^(r+1+n) • t := by
      have e := congrArg b.hom hh
      simp only [map_nsmul, hom_pack] at e
      rw [e, he, hn]
    obtain ⟨x,hx⟩ := ih (r+1) (b.divideHigh r c) h'
    rw [hn,hh] at hx
    exact ⟨x,hx⟩

theorem hom_reflects_primary_multiples {k : ℕ} (x : b.OrderSum)
    (h : b.hom x ∈ multiplesSub A (p^k)) : x ∈ multiplesSub b.OrderSum (p^k) := by
  obtain ⟨c,rfl⟩ := cyclicPack_surjective (fun i : b.index => p^(b.degree i)) x
  obtain ⟨t,ht⟩ := h
  change p^k • t = b.hom (cyclicPack (fun i : b.index => p^(b.degree i)) c) at ht
  rw [hom_pack] at ht
  have hh : p^0 • assemble b.lift c = p^(0+k) • t := by simpa using ht.symm
  obtain ⟨z,hz⟩ := b.extractPower_aux t k 0 c hh
  exact ⟨z, by simpa using hz⟩

theorem hom_injective : Function.Injective b.hom := by
  rw [← AddMonoidHom.ker_eq_bot_iff]
  apply bot_unique
  intro x hx
  have h : b.hom x = 0 := AddMonoidHom.mem_ker.mp hx
  change x = 0
  ext i
  have hm : b.hom x ∈ multiplesSub A (p^(b.degree i)) := ⟨0, by rw [h]; exact nsmul_zero _⟩
  obtain ⟨z,hz⟩ := b.hom_reflects_primary_multiples x hm
  change p^(b.degree i) • z = x at hz
  have e := congrArg (fun y : b.OrderSum => y i) hz
  rw [cyclicSum_nsmul_apply, cyclicCoeff_killed] at e
  exact e.symm

theorem hom_surjects_mod_prime : Function.Surjective (quotientOfHom p b.hom) := by
  intro z
  obtain ⟨c,hc⟩ := integerResidues_surjective b.index p (Fact.out : p.Prime).pos (b.basis.repr z)
  refine ⟨quotientMod b.OrderSum p (cyclicPack _ c), b.basis.repr.injective ?_⟩
  rw [quotientOfHom_quotient, hom_repr, hc]

theorem hom_bijective_mod_powers (k : ℕ) :
    Function.Bijective (quotientOfHom (p^k) b.hom) := by
  refine ⟨?_, quotientOfHom_surjective b.hom b.hom_surjects_mod_prime k⟩
  intro a c e
  obtain ⟨x,rfl⟩ := quotientMod_surjective b.OrderSum (p^k) a
  obtain ⟨y,rfl⟩ := quotientMod_surjective b.OrderSum (p^k) c
  simp only [quotientOfHom_quotient] at e
  apply quotientMod_eq_iff.mpr
  apply b.hom_reflects_primary_multiples
  rw [map_sub]
  exact quotientMod_eq_iff.mp e

end AdaptedPrimeLift

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.AdaptedPrimeLift.hom_injective
#print axioms InvariantsUniversality.Coordinates.AdaptedPrimeLift.hom_bijective_mod_powers
