import IU1077FilledAxes
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

def PrimeAxes (L : Stage) (p : ℕ) := ∀ x : L.Q, x ≠ 1 → IsOfFinOrder x →
  orderOf x = p ∧ axisGroup x = zpowers x

variable {p : ℕ} (ax : PrimeAxes L p)

include ax
theorem prime_commute {x y : L.Q} (nx : x ≠ 1) (fx : IsOfFinOrder x)
    (c : Commute x y) : IsOfFinOrder y := by
  have m : y ∈ axisGroup x := mem_centralizer_singleton_iff.mpr c.symm
  rw [(ax x nx fx).2] at m
  exact fx.of_mem_zpowers m

theorem prime_finite (hp : Nat.Prime p) : PrimeFinite L := by
  intro H hH
  by_cases z : H = ⊥
  · exact Or.inl (by rw [z,card_bot])
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr z
  have ht (g : H) := H.subtype.isOfFinOrder (isOfFinOrder_of_finite g)
  have pgrp : IsPGroup p H := by
    intro g
    refine ⟨1,?_⟩
    rw [pow_one]
    apply Subtype.ext
    change g.val^p = 1
    by_cases n : g.val = 1
    · rw [n,one_pow]
    rw [← (ax g.val n (ht g)).1,pow_orderOf_eq_one]
  have := pgrp.center_nontrivial
  obtain ⟨u,hu⟩ := exists_ne (1 : Subgroup.center H)
  have ne : u.val.val ≠ 1 := fun e => hu (Subtype.ext (Subtype.ext e))
  obtain ⟨o,c⟩ := ax u.val.val ne (ht u.val)
  have e : H = zpowers u.val.val := by
    apply le_antisymm _ (zpowers_le.mpr u.val.property)
    rw [← c]
    intro y hy
    exact mem_centralizer_singleton_iff.mpr (congrArg Subtype.val
      (Subgroup.mem_center_iff.mp u.property ⟨y,hy⟩))
  right
  rwa [e,Nat.card_zpowers,o]

end
end IU1077.Cap.Filling
