module

public import Split
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Equiv.Defs

/-! Spectral cuts and subspace displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 480000
noncomputable section

namespace Spectral
open Finset Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (S : Submodule K V)

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

structure Pairing (H K : Type*) [AddCommGroup H] [Fintype H] [Field K] where
  value : H → H → K
  card : (Fintype.card H : K) ≠ 0
  zero : ∀ i, value i 0 = 1
  add : ∀ i a b, value i (a+b) = value i a * value i b
  symmetry : ∀ i j, value i j = value j i
  separate : ∀ i j, i ≠ j → ∃ b, value i b ≠ value j b

structure Motion (H K V : Type*) [AddCommGroup H] [Field K] [AddCommGroup V] [Module K V] where
  move : H → (V ≃ₗ[K] V)
  zero : ∀ x, move 0 x = x
  add : ∀ i j x, move (i+j) x = move i (move j x)

namespace Pairing
variable (χ : Pairing H K) (U : Motion H K V)

lemma left_zero (a : H) : χ.value 0 a = 1 := by rw [χ.symmetry, χ.zero]

lemma char_sum (a : H) :
    ∑ i, χ.value i a = if a = 0 then (Fintype.card H : K) else 0 := by
  by_cases ha : a = 0
  · simp [ha,χ.zero]
  obtain ⟨b,hb⟩ := χ.separate a 0 ha
  rw [χ.left_zero] at hb
  rw [if_neg ha]
  have h : χ.value a b * ∑ i, χ.value i a = ∑ i, χ.value i a := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft b)
    intro i
    change χ.value a b * χ.value i a = χ.value (b+i) a
    rw [χ.symmetry i a,χ.symmetry (b+i) a,χ.add]
  exact (mul_eq_zero.mp (show (χ.value a b - 1) * ∑ i, χ.value i a = 0 by
    rw [sub_mul,one_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hb)

def atom (i : H) : V →ₗ[K] V :=
  (Fintype.card H : K)⁻¹ • ∑ a, χ.value i (-a) • (U.move a).toLinearMap

lemma atom_apply (i : H) (x : V) : χ.atom U i x =
    (Fintype.card H : K)⁻¹ • ∑ a, χ.value i (-a) • U.move a x := by
  simp only [atom, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe]

lemma complete (x : V) : ∑ i, χ.atom U i x = x := by
  simp only [atom_apply]
  rw [← Finset.smul_sum,Finset.sum_comm]
  simp_rw [← Finset.sum_smul, χ.char_sum, neg_eq_zero]
  rw [Finset.sum_eq_single_of_mem (0:H) (mem_univ _)]
  · simp only [ite_true, U.zero, inv_smul_smul₀ χ.card]
  · intro a _ ha
    rw [if_neg ha, zero_smul]

lemma diagonal (i b : H) (x : V) : χ.atom U i (U.move b x) = χ.value i b • χ.atom U i x := by
  rw [atom_apply, atom_apply, smul_comm (χ.value i b)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.addRight b)
  intro a
  change χ.value i (-a) • U.move a (U.move b x) =
    χ.value i b • χ.value i (-(a+b)) • U.move (a+b) x
  rw [smul_smul,← χ.add, ← U.add,neg_add_rev, add_neg_cancel_left]

lemma commutes (i b : H) (x : V) :
    U.move b (χ.atom U i x) = χ.atom U i (U.move b x) := by
  rw [atom_apply,atom_apply,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, ← U.add, ← U.add,add_comm b a]

lemma disjoint (i j : H) (h : i ≠ j) (x : V) : χ.atom U i (χ.atom U j x) = 0 := by
  obtain ⟨b,hb⟩ := χ.separate i j h
  have hh := χ.diagonal U i b (χ.atom U j x)
  rw [χ.commutes, χ.diagonal, map_smul] at hh
  exact (smul_eq_zero.mp (show (χ.value i b - χ.value j b) • χ.atom U i (χ.atom U j x) = 0 by
    rw [sub_smul,hh,sub_self])).resolve_left (sub_ne_zero.mpr hb)

def spectrum : Spectrum H K V where
  atom := χ.atom U
  complete := χ.complete U
  extract i j x := by
    by_cases h : i = j
    · subst j
      have hh := χ.complete U (χ.atom U i x)
      rw [Finset.sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => χ.disjoint U j i hj x)] at hh
      exact hh.trans (if_pos rfl).symm
    · rw [if_neg h]; exact χ.disjoint U i j h x

end Pairing
end Spectral
