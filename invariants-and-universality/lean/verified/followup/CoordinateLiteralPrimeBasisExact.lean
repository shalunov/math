module
public import CoordinateModuloEveryIntegerExact
public import Mathlib.Algebra.Module.TransferInstance

@[expose] public section
universe u v w

namespace InvariantsUniversality.Coordinates
open scoped Classical
open InvariantsUniversality.LevelDivision
noncomputable section

def literalPrimePowerBasis {A I : Type*} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    {p : ℕ} [Fact p.Prime] (b : Module.Basis I (ZMod p) (Modulo A p))
    (v : I → A) (hv : ∀ i, quotientMod A p (v i) = b i) (k : ℕ) :
    let E := liftedBasisPower hA b v hv k
    letI := E.module (ZMod (p^k))
    Module.Basis I (ZMod (p^k)) (Modulo A (p^k)) := by
  let E := liftedBasisPower hA b v hv k
  let := E.module (ZMod (p^k))
  exact .ofRepr (E.linearEquiv (ZMod (p^k)))

theorem literalPrimePowerBasis_lift {A I : Type*} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    {p : ℕ} [Fact p.Prime] (b : Module.Basis I (ZMod p) (Modulo A p))
    (v : I → A) (hv : ∀ i, quotientMod A p (v i) = b i) (k : ℕ) (i : I) :
    literalPrimePowerBasis hA b v hv k i = quotientMod A (p^k) (v i) := by
  let E := liftedBasisPower hA b v hv k
  apply E.injective
  change E (E.symm (Finsupp.single i 1)) = E (quotientMod A (p^k) (v i))
  rw [AddEquiv.apply_symm_apply]
  have h := liftedBasisPower_assemble hA b v hv k (Finsupp.single i (1 : ℤ))
  rw [assemble_single,one_zsmul,integerResidues,Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapRange_single] at h
  change E (quotientMod A (p^k) (v i)) = Finsupp.single i ((1 : ℤ) : ZMod (p^k)) at h
  rw [Int.cast_one] at h
  exact h.symm

theorem literalPrimePowerScalar {A I : Type*} [AddCommGroup A] (hA : TorsionFreeByPositive A)
    {p : ℕ} [Fact p.Prime] (b : Module.Basis I (ZMod p) (Modulo A p))
    (v : I → A) (hv : ∀ i, quotientMod A p (v i) = b i) (k : ℕ) :
    let E := liftedBasisPower hA b v hv k
    letI := E.module (ZMod (p^k))
    ∀ (z : ℤ) (x : Modulo A (p^k)), (z : ZMod (p^k)) • x = z • x := by
  let E := liftedBasisPower hA b v hv k
  let := E.module (ZMod (p^k))
  exact fun z x => Int.cast_smul_eq_zsmul (R := ZMod (p^k)) z x

theorem exists_labeled_Q_coordinates (Q X : Type u) [AddCommGroup Q]
    (hq : TorsionFreeByPositive Q) (small : Cardinal.mk Q ≤ Cardinal.mk X) :
    ∃ b : PrimeLiftFamily Q X, ∃ f : Q →+ FactorialCompletion X, ∀ p : PrimeNat,
      ∀ (k : ℕ) (x : Q), reduce X (p.val^k) (Nat.pow_pos p.property.pos) (f x) = powerRead hq b p k x :=
  ⟨choosePrimeLiftFamily Q X small,homToR hq (choosePrimeLiftFamily Q X small),
    homToR_prime_power hq (choosePrimeLiftFamily Q X small)⟩

end
end InvariantsUniversality.Coordinates
#print axioms InvariantsUniversality.Coordinates.literalPrimePowerBasis_lift
#print axioms InvariantsUniversality.Coordinates.literalPrimePowerScalar
#print axioms InvariantsUniversality.Coordinates.exists_labeled_Q_coordinates
