module
public import JointGroupsContinuumLowerExact
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def primeEnumeration : ℕ ↪ {p : ℕ // p.Prime} :=
  letI : Infinite {p : ℕ // p.Prime} := (Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime).to_subtype
  Infinite.natEmbedding _

def primeReciprocal (j : ℕ) : ℚ := ((primeEnumeration j).val : ℚ)⁻¹

theorem primeReciprocal_den (j : ℕ) : (primeReciprocal j).den = (primeEnumeration j).val := by
  have h0 : ((primeEnumeration j).val : ℚ) ≠ 0 := by
    exact_mod_cast (primeEnumeration j).property.ne_zero
  simp [primeReciprocal,Rat.den_inv_of_ne_zero h0]

def primeFreeDenominator (p : ℕ) (hp : p.Prime) : AddSubgroup ℚ where
  carrier := {q | ¬p ∣ q.den}
  zero_mem' := by simpa using hp.not_dvd_one
  add_mem' := fun hx hy hz =>
    (hp.dvd_mul.mp (hz.trans (Rat.add_den_dvd _ _))).elim hx hy
  neg_mem' := fun hx => by simpa using hx

def rationalMarkedKernel (E : RealAlphabet.{u}) : AddSubgroup ℚ :=
  AddSubgroup.closure (insert 1 {q | ∃ j : ULift.{u} ℕ, j ∈ E ∧ q = primeReciprocal j.down})

theorem primeReciprocal_mem_kernel_iff (E : RealAlphabet.{u}) (j : ULift.{u} ℕ) :
    primeReciprocal j.down ∈ rationalMarkedKernel E ↔ j ∈ E := by
  refine ⟨fun h => ?_,fun h => AddSubgroup.subset_closure (Or.inr ⟨j,h,rfl⟩)⟩
  by_contra hj
  let p := (primeEnumeration j.down).val
  have hp : p.Prime := (primeEnumeration j.down).property
  have hk : rationalMarkedKernel E ≤ primeFreeDenominator p hp := by
    apply (AddSubgroup.closure_le _).mpr
    rintro q (h1 | ⟨k,hk,rfl⟩)
    · subst q
      change ¬p ∣ (1 : ℚ).den
      simpa using hp.not_dvd_one
    · change ¬ p ∣ (primeReciprocal k.down).den
      rw [primeReciprocal_den]
      intro hd
      have hEq : p = (primeEnumeration k.down).val :=
        ((Nat.dvd_prime (primeEnumeration k.down).property).mp hd).resolve_left hp.ne_one
      have hjk : j = k := ULift.ext (primeEnumeration.injective (Subtype.ext hEq))
      exact hj (hjk ▸ hk)
  have hf : ¬ p ∣ (primeReciprocal j.down).den := hk h
  rw [primeReciprocal_den] at hf
  exact hf dvd_rfl

theorem rationalMarkedKernel_injective : Function.Injective (rationalMarkedKernel.{u}) := by
  intro E F h
  ext j
  rw [← primeReciprocal_mem_kernel_iff,← primeReciprocal_mem_kernel_iff,h]

#print axioms rationalMarkedKernel_injective
end
end IU.Root.Ch17.JointGroups
