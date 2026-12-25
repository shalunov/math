import PID.BoundedLayer
import Mathlib.Data.Finsupp.ToDFinsupp

/-! The bounded torsion theorem, with no finiteness hypothesis on the module.
The primary factors are indexed by primes dividing the annihilating ideal.
The multiplicity of each cyclic summand is unrestricted. -/

noncomputable section

namespace PIDVariant

open scoped DirectSum
open Submodule UniqueFactorizationMonoid

universe u
variable {R M : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M]

/-- Split off the summands of maximal length, and continue in the quotient
with the exponent lowered by one. -/
theorem bounded_primary_layers {p : R} (hp : Irreducible p) (e : ℕ)
    (hM : Module.IsTorsionBy R M (p ^ e)) :
    ∃ (I : Type u) (J : I → Type u) (d : I → ℕ), (∀ i, 0 < d i ∧ d i ≤ e) ∧
      Nonempty (M ≃ₗ[R] ⨁ i, J i →₀ R ⧸ Ideal.span {p ^ d i}) := by
  classical
  induction e generalizing M with
  | zero =>
    have he (x : M) : x = 0 := by simpa using (@hM x)
    have : Subsingleton M := ⟨fun x y => (he x).trans (he y).symm⟩
    refine ⟨PEmpty, fun _ => PEmpty, fun _ => 0, fun i => PEmpty.elim i, ⟨?_⟩⟩
    exact LinearEquiv.ofSubsingleton _ _
  | succ e ih =>
    obtain ⟨ι, j, s, hs, hq⟩ := split_longest_layer hp e hM
    obtain ⟨I, J, d, hd, ⟨f⟩⟩ := ih hq
    let K : Option I → Type u := fun i => Option.elim i ι J
    let D : Option I → ℕ := fun i => Option.elim i (e+1) d
    refine ⟨Option I, K, D, ?_, ⟨?_⟩⟩
    · rintro (_ | i)
      · exact ⟨Nat.succ_pos _, le_rfl⟩
      · exact ⟨(hd i).1, (hd i).2.trans (Nat.le_succ _)⟩
    · let L := LinearMap.range j
      let g := lequivProdOfLeftSplitExact L.mkQ_surjective (show LinearMap.range j =
        LinearMap.ker L.mkQ from L.ker_mkQ.symm) hs
      exact g.symm.trans (((LinearEquiv.refl R _).prodCongr f).trans
        (DirectSum.lequivProdDirectSum (R := R)
          (α := fun i => K i →₀ R ⧸ Ideal.span {p ^ D i})).symm)

/-- Flatten the multiplicity spaces in the primary case. -/
theorem bounded_primary {p : R} (hp : Irreducible p) (e : ℕ)
    (hM : Module.IsTorsionBy R M (p ^ e)) :
    ∃ (ι : Type u) (d : ι → ℕ), (∀ i, 0 < d i ∧ d i ≤ e) ∧
      Nonempty (M ≃ₗ[R] ⨁ i, R ⧸ Ideal.span {p ^ d i}) := by
  classical
  obtain ⟨I, J, d, hd, ⟨f⟩⟩ := bounded_primary_layers hp e hM
  refine ⟨Σ i, J i, fun i => d i.1, fun i => hd i.1, ⟨?_⟩⟩
  let g (i : I) : (J i →₀ R ⧸ Ideal.span {p ^ d i}) ≃ₗ[R]
      ⨁ _ : J i, R ⧸ Ideal.span {p ^ d i} := finsuppLequivDFinsupp R
  exact f.trans ((DFinsupp.mapRange.linearEquiv g).trans (DirectSum.sigmaLcurryEquiv R).symm)

/-- Split into the finitely many primary submodules for the prime divisors
of (a). The Dedekind-domain result requires only annihilation by the ideal. -/
theorem bounded_primary_splitting {a : R} (ha : a ≠ 0) (h : Module.IsTorsionBy R M a) :
    ∃ (ι : Type u) (_ : Fintype ι) (_ : DecidableEq ι) (p : ι → R)
        (_ : ∀ i, Irreducible (p i)) (e : ι → ℕ),
      DirectSum.IsInternal fun i => torsionBy R M (p i ^ e i) := by
  let A := Ideal.span {a}
  have hA : A ≠ ⊥ := (Ideal.span_singleton_eq_bot.not).mpr ha
  have hA' : Module.IsTorsionBySet R M A := (Module.isTorsionBySet_span_singleton_iff a).mpr h
  let P := (factors A).toFinset
  let p (i : P) := IsPrincipal.generator (i : Ideal R)
  let e (i : P) := (factors A).count (i : Ideal R)
  refine ⟨P, Finset.fintypeCoeSort _, inferInstance, p, ?_, e, ?_⟩
  · rintro ⟨i, hi⟩
    have hi' := prime_of_factor i (Multiset.mem_toFinset.mp hi)
    have := Ideal.isPrime_of_prime hi'
    exact (IsPrincipal.prime_generator_of_isPrime i hi'.ne_zero).irreducible
  · convert! isInternal_prime_power_torsion_of_is_torsion_by_ideal hA hA'
    rw [← torsionBySet_ideal_span_singleton_eq, ← Ideal.span_singleton_pow,
      Ideal.span_singleton_generator]

/-- Every module over a PID killed by a nonzero element is an arbitrary
direct sum of nontrivial cyclic quotients. -/
theorem bounded_decomposition {a : R} (ha : a ≠ 0) (h : Module.IsTorsionBy R M a) :
    ∃ (ι : Type u) (d : ι → R), (∀ i, d i ≠ 0 ∧ ¬ IsUnit (d i)) ∧
      Nonempty (M ≃ₗ[R] ⨁ i, R ⧸ Ideal.span {d i}) := by
  obtain ⟨I, _, _, p, hp, e, hs⟩ := bounded_primary_splitting ha h
  choose J d hd f using fun i => bounded_primary (hp i) (e i)
    (torsionBy_isTorsionBy (M := M) (p i ^ e i))
  refine ⟨Σ i, J i, fun i => p i.1 ^ d i.1 i.2, ?_, ⟨?_⟩⟩
  · rintro ⟨i, j⟩
    exact ⟨pow_ne_zero _ (hp i).ne_zero,
      fun h' => (hp i).not_isUnit ((isUnit_pow_iff (hd i j).1.ne').mp h')⟩
  · exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hs).symm.trans
      ((DFinsupp.mapRange.linearEquiv fun i => (f i).some).trans
        (DirectSum.sigmaLcurryEquiv R).symm)

end PIDVariant
