import HGModulus1645
import JointGroupsPrimeTableExact

/-! The ordinary pairing groups used for the Boolean commutator tests.
    The exponent and generator arguments use the public power formula
    and the injectivity of the public cyclic generators. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU.Root.Ch17.JointGroups
open scoped DirectSum Classical
universe u
variable {a : Cardinal.{u}} {m : ℕ}

namespace HG

theorem basis_injective (hm : 2 ≤ m) : Function.Injective (basis (a := a) m) := by
  intro i j h
  apply primeUnit_injective hm
  exact (directSum_unit_eq m i).symm.trans (h.trans (directSum_unit_eq m j))

theorem power_eq_unit {e : ℕ} (he : m ∣ e) (hb : m ∣ e.choose 2)
    (σ : GTBits a) (x : X a m) : GTPow (mul σ) unit x e = unit := by
  have hv (z : Vec a m) : e • z = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (primeAxes_nsmul m z)) he)
  have hz (n : ℕ) (hn : m ∣ n) (z : C.{u} m) : n • z = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (annihilate z)) hn)
  apply (identify m σ).injective
  rw [pow_eq]
  refine PairingGroup.extensionality ((PairingGroup.pow_left _ e).trans (hv _))
    ((PairingGroup.pow_right _ e).trans (hv _)) ?_
  rw [PairingGroup.pow_center, hz e he, hz _ hb, zero_add]
  rfl

theorem center_pow (σ : GTBits a) (x : X a m) (hx : x ∈ center) :
    GTPow (mul σ) unit x m = unit := by
  rcases x with ⟨l,r,z⟩
  change l = 0 ∧ r = 0 at hx
  obtain ⟨rfl,rfl⟩ := hx
  apply (identify m σ).injective
  rw [pow_eq]
  let h := PairingGroup.centerEmbedding (form m σ)
  change (h (Multiplicative.ofAdd z))^m = 1
  rw [← map_pow, show (Multiplicative.ofAdd z)^m = 1 from annihilate z, map_one]

theorem modulus_divides (e : ℕ) (he : 3 ≤ e) :
    modulus (.exponent e he) ∣ e ∧ modulus (.exponent e he) ∣ e.choose 2 := by
  change (if Odd e then e else e / 2) ∣ e ∧ (if Odd e then e else e / 2) ∣ e.choose 2
  by_cases ho : Odd e
  · rw [ite_eq_left ho]
    exact ⟨dvd_refl _, choose_two_dvd_odd ho⟩
  · rw [ite_eq_right ho]
    exact even_dvd ho

/-- All operations are defined on one and the same set, with distinct
    row and column labels independent of the requested table. -/
def ground (ha : ℵ₀ ≤ a) (L : Law) : GroundTest a L where
  X := X a (modulus L)
  size := size ha (modulus_ge L)
  one := unit
  inv := inv
  mul := mul
  R := row (modulus L)
  S := col (modulus L)
  rinj := fun _ _ h => basis_injective (modulus_ge L) (congrArg Prod.fst h)
  sinj := fun _ _ h => basis_injective (modulus_ge L) (congrArg (fun z => z.2.1) h)
  apart := apart (modulus_ge L)
  inv_dep := inv_dep
  mul_dep := mul_dep
  assoc := assoc
  left := left
  right := right
  inverse := inverse
  center := center
  one_mem := ⟨rfl,rfl⟩
  closed := closed
  comm := comm
  central := central
  exponent := by
    intro e he h
    subst L
    exact power_eq_unit (modulus_divides e he).1 (modulus_divides e he).2
  derived := by
    intro n hn h
    subst L
    exact center_pow
  small := by
    intro b h
    subst L
    exact small_center
  four := by
    intro h
    subst L
    exact power_eq_unit (m := 2) (e := 4) (by decide) (by decide)
  test := fun σ => test σ (modulus_ge L)

end HG

theorem heisenberg (ha : ℵ₀ ≤ a) (L : Law) : Nonempty (GroundTest a L) :=
  ⟨HG.ground ha L⟩

end IU1645
end

#print axioms IU1645.HG.basis_injective
#print axioms IU1645.HG.power_eq_unit
#print axioms IU1645.HG.center_pow
#print axioms IU1645.heisenberg
