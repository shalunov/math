module
public import CoordinateModuloExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped BigOperators Classical
open InvariantsUniversality.LevelDivision
noncomputable section

theorem multiples_integer_eq (I : Type*) (m : ℕ) :
    multiplesSub (I →₀ ℤ) m = multiplesOf I m := rfl

def coefficientHom (I : Type*) (m : ℕ) : Modulo (I →₀ ℤ) m →+ Residues I m :=
  QuotientAddGroup.lift _ (integerResidues I m) (by
    rw [integerResidues_ker, multiples_integer_eq])

@[simp] theorem coefficientHom_quotient {I : Type*} (m : ℕ) (a : I →₀ ℤ) :
    coefficientHom I m (quotientMod (I →₀ ℤ) m a) = integerResidues I m a := rfl

theorem coefficientHom_bijective (I : Type*) (m : ℕ) (hm : 0 < m) :
    Function.Bijective (coefficientHom I m) := by
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := quotientMod_surjective (I →₀ ℤ) m x
    obtain ⟨b,rfl⟩ := quotientMod_surjective (I →₀ ℤ) m y
    simp only [coefficientHom_quotient] at he
    apply quotientMod_eq_iff.mpr
    have h : a-b ∈ (integerResidues I m).ker := by simp [map_sub, he]
    rw [integerResidues_ker, ← multiples_integer_eq] at h
    exact h
  · intro x
    obtain ⟨a,rfl⟩ := integerResidues_surjective I m hm x
    exact ⟨quotientMod (I →₀ ℤ) m a,rfl⟩

def coefficientEquiv (I : Type*) (m : ℕ) (hm : 0 < m) :
    Modulo (I →₀ ℤ) m ≃+ Residues I m :=
  AddEquiv.ofBijective (coefficientHom I m) (coefficientHom_bijective I m hm)

@[simp] theorem coefficientEquiv_quotient {I : Type*} {m : ℕ} (hm : 0 < m) (a : I →₀ ℤ) :
    coefficientEquiv I m hm (quotientMod (I →₀ ℤ) m a) = integerResidues I m a := rfl

theorem coefficientEquiv_reduce {I : Type*} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n)
    (a : Modulo (I →₀ ℤ) n) :
    reduceResidues I h (coefficientEquiv I n hn a) =
      coefficientEquiv I m hm (moduloReduction (I →₀ ℤ) h a) := by
  obtain ⟨z,rfl⟩ := quotientMod_surjective (I →₀ ℤ) n a
  exact integerResidues_reduce h z

theorem prime_basis_comparison {A I : Type*} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    (basis : Module.Basis I (ZMod p) (Modulo A p)) (v : I → A)
    (hv : ∀ i, quotientMod A p (v i) = basis i) (c : I →₀ ℤ) :
    basis.repr (quotientMod A p (assemble v c)) = integerResidues I p c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i z =>
    rw [assemble_single, map_zsmul, hv, ← quotientPrime_intCast_smul, map_smul,
      Module.Basis.repr_self]
    rw [integerResidues, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl

theorem lifted_basis_bijective_prime {A I : Type*} [AddCommGroup A] {p : ℕ} [Fact p.Prime]
    (basis : Module.Basis I (ZMod p) (Modulo A p)) (v : I → A)
    (hv : ∀ i, quotientMod A p (v i) = basis i) :
    Function.Bijective (quotientOfHom p (assemble v)) := by
  have hp := (Fact.out : p.Prime).pos
  have he (a : Modulo (I →₀ ℤ) p) :
      basis.repr (quotientOfHom p (assemble v) a) = coefficientEquiv I p hp a := by
    obtain ⟨c,rfl⟩ := quotientMod_surjective (I →₀ ℤ) p a
    exact prime_basis_comparison basis v hv c
  constructor
  · intro a b h
    apply (coefficientEquiv I p hp).injective
    rw [← he a, ← he b, h]
  · intro a
    let b := (coefficientEquiv I p hp).symm (basis.repr a)
    refine ⟨b,basis.repr.injective ?_⟩
    rw [he]
    exact (coefficientEquiv I p hp).apply_symm_apply _

def TorsionFreeByPositive (A : Type*) [AddCommGroup A] : Prop :=
  ∀ n : ℕ, 0 < n → Function.Injective (fun x : A => n • x)

def liftedBasisAssemblyExact {A I : Type*} [AddCommGroup A]
    (hA : TorsionFreeByPositive A) {p : ℕ} [Fact p.Prime]
    (basis : Module.Basis I (ZMod p) (Modulo A p)) (v : I → A)
    (hv : ∀ i, quotientMod A p (v i) = basis i) (k : ℕ) :
    Modulo (I →₀ ℤ) (p^k) ≃+ Modulo A (p^k) :=
  let h := lifted_basis_bijective_prime basis v hv
  let f := assemble v
  AddEquiv.ofBijective (quotientOfHom (p^k) f)
    ⟨quotientOfHom_torsionFree_injective f (hA p (Fact.out : p.Prime).pos) h.1 k,
      quotientOfHom_surjective f h.2 k⟩

def liftedBasisPower {A I : Type*} [AddCommGroup A]
    (hA : TorsionFreeByPositive A) {p : ℕ} [Fact p.Prime]
    (basis : Module.Basis I (ZMod p) (Modulo A p)) (v : I → A)
    (hv : ∀ i, quotientMod A p (v i) = basis i) (k : ℕ) :
    Modulo A (p^k) ≃+ Residues I (p^k) :=
  (liftedBasisAssemblyExact hA basis v hv k).symm.trans
    (coefficientEquiv _ _ (Nat.pow_pos (Fact.out : p.Prime).pos))

theorem liftedBasisPower_assemble {A I : Type*} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    {p : ℕ} [Fact p.Prime] (basis : Module.Basis I (ZMod p) (Modulo A p))
    (v : I → A) (hv : ∀ i, quotientMod A p (v i) = basis i) (k : ℕ) (c : I →₀ ℤ) :
    liftedBasisPower hA basis v hv k (quotientMod A (p^k) (assemble v c)) =
      integerResidues I (p^k) c := by
  unfold liftedBasisPower
  rw [AddEquiv.trans_apply]
  let e := liftedBasisAssemblyExact hA basis v hv k
  change coefficientEquiv I (p^k) _ (e.symm (e (quotientMod (I →₀ ℤ) (p^k) c))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

theorem liftedBasisPower_coherent {A I : Type*} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    {p : ℕ} [Fact p.Prime] (basis : Module.Basis I (ZMod p) (Modulo A p))
    (v : I → A) (hv : ∀ i, quotientMod A p (v i) = basis i) {k l : ℕ} (hkl : k ≤ l)
    (a : Modulo A (p^l)) :
    reduceResidues I (pow_dvd_pow p hkl) (liftedBasisPower hA basis v hv l a) =
      liftedBasisPower hA basis v hv k (moduloReduction A (pow_dvd_pow p hkl) a) := by
  obtain ⟨b,rfl⟩ := quotientOfHom_surjective (assemble v)
    (lifted_basis_bijective_prime basis v hv).2 l a
  obtain ⟨c,rfl⟩ := quotientMod_surjective (I →₀ ℤ) (p^l) b
  simp only [quotientOfHom_quotient, moduloReduction_quotient, liftedBasisPower_assemble]
  exact integerResidues_reduce (pow_dvd_pow p hkl) c

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.liftedBasisPower
#print axioms InvariantsUniversality.Coordinates.liftedBasisPower_coherent
