module
public import JointGroupsPrimeTableExact
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section
universe u

namespace InvariantsUniversality.OmittedGroup
open IU.Root.Ch17.JointGroups
open scoped DirectSum Cardinal commutatorElement Classical
noncomputable section

abbrev ZCenter (p : ℕ) := ULift.{u} (IntCyclic p)

def centerOne (p : ℕ) : ZCenter.{u} p := ⟨intCyclicOne p⟩

theorem centerOne_ne_zero {p : ℕ} (hp : Nat.Prime p) : centerOne.{u} p ≠ 0 := by
  intro h
  have hn : ((1 : ℤ) : IntCyclic p) = 0 := congrArg ULift.down h
  have hc : (1 : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := (QuotientAddGroup.eq_zero_iff 1).mp hn
  have hd : (p : ℤ) ∣ 1 := Int.mem_zmultiples_iff.mp hc
  have hd' : p ∣ 1 := by exact_mod_cast hd
  exact hp.ne_one (Nat.dvd_one.mp hd')

theorem center_nsmul (p : ℕ) (x : ZCenter.{u} p) : p • x = 0 :=
  ULift.ext (intCyclic_nsmul p x.down)

theorem center_card {p : ℕ} (hp : Nat.Prime p) : #(ZCenter.{u} p) = p := by
  rw [Cardinal.mk_uLift, intCyclic_card_of_pos hp.pos, Cardinal.lift_natCast]

abbrev PrimePair (V : Type u) (p : ℕ) := PrimeAxis V p →+ PrimeAxis V p →+ ZCenter.{u} p

def unitComm {V : Type u} (p : ℕ) (R : V → V → Prop) : PrimePair V p := by
  classical
  exact formsOnCyclicSums (fun _ => p) (fun _ => p) (fun i j => if R i j then centerOne p else 0)

theorem unitComm_basis {V : Type u} (p : ℕ) (R : V → V → Prop) (i j : V) :
    unitComm p R (primeUnit p i) (primeUnit p j) = (if R i j then centerOne p else 0) := by
  classical
  unfold unitComm
  rw [← directSum_unit_eq, ← directSum_unit_eq, formsOnCyclicSums_generator]
  have h (x : ZCenter.{u} p) : (p : ℤ) • x = 0 := by
    rw [natCast_zsmul, center_nsmul]
  simp [clippedValue, h]

def distinguished {V : Type u} {p : ℕ} (t : PrimePair V p) : PairingGroup t :=
  PairingGroup.centerEmbedding t (Multiplicative.ofAdd (centerOne p))

theorem distinguished_central {V : Type u} {p : ℕ} (t : PrimePair V p) :
    distinguished t ∈ Subgroup.center (PairingGroup t) :=
  Subgroup.mem_center_iff.mpr
    (fun x => (PairingGroup.center_commutes x (Multiplicative.ofAdd (centerOne p))).eq)

theorem distinguished_order {V : Type u} {p : ℕ} (hp : Nat.Prime p) (t : PrimePair V p) :
    orderOf (distinguished t) = p := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  apply orderOf_eq_prime
  · unfold distinguished
    rw [← map_pow]
    have hz : (Multiplicative.ofAdd (centerOne p)) ^ p = (1 : Multiplicative (ZCenter.{u} p)) :=
      congrArg Multiplicative.ofAdd (center_nsmul p (centerOne p))
    rw [hz, map_one]
  · intro hz
    exact centerOne_ne_zero hp (congrArg PairingGroup.center hz)

theorem omitted_pair_derived_card {V : Type u} {p : ℕ} (hp : Nat.Prime p) (t : PrimePair V p) :
    #(commutator (PairingGroup t)) ≤ (p : Cardinal.{u}) := by
  let f := PairingGroup.centerEmbedding t
  calc
    _ ≤ #f.range := Cardinal.mk_le_mk_of_subset PairingGroup.commutator_le_centerEmbedding
    _ ≤ #(Multiplicative (ZCenter.{u} p)) := Cardinal.mk_le_of_surjective f.rangeRestrict_surjective
    _ = p := (Cardinal.mk_multiplicative).trans (center_card hp)

theorem omitted_pair_exponent {V : Type u} {p : ℕ} (hp : Nat.Prime p) (t : PrimePair V p) :
    ExponentDivides (if p = 2 then 4 else p) (PairingGroup t) := by
  let e := if p = 2 then 4 else p
  have div_e : p ∣ e := by
    by_cases h : p = 2
    · subst p; decide
    · simp [e, h]
  have div_two : p ∣ e.choose 2 := by
    by_cases h : p = 2
    · subst p; decide
    · simpa [e, h] using choose_two_dvd_odd (hp.odd_of_ne_two h)
  have vanish {A : Type u} [AddMonoid A] (x : A) (hx : p • x = 0) {n : ℕ} (hn : p ∣ n) :
      n • x = 0 := by
    obtain ⟨k, rfl⟩ := hn
    rw [Nat.mul_comm, mul_smul, hx, smul_zero]
  intro x
  change x ^ e = 1
  apply PairingGroup.extensionality
  · rw [PairingGroup.pow_left, vanish _ (primeAxes_nsmul p x.left) div_e]
    rfl
  · rw [PairingGroup.pow_right, vanish _ (primeAxes_nsmul p x.right) div_e]
    rfl
  · rw [PairingGroup.pow_center, vanish _ (center_nsmul p x.center) div_e,
      vanish _ (center_nsmul p (t x.left x.right)) div_two, add_zero]
    rfl

end
end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.distinguished_order
#print axioms InvariantsUniversality.OmittedGroup.omitted_pair_derived_card
#print axioms InvariantsUniversality.OmittedGroup.omitted_pair_exponent
