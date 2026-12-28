import IU1077OrbitCount
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] [Finite G]
theorem slot_onto (h : ∀ x : G, x ≠ 1 → PrimeOrbit x) {x : G} (nx : x ≠ 1) :
    Surjective (slot x) := by
  rintro ⟨y,ny⟩
  by_contra bad
  have m : ∀ u v, slot x u ≠ slot y v :=
    fun _ _ e => bad (slot_meet (h y ny) ny e)
  have j : Injective (Sum.elim (slot x) (slot y)) := by
    rintro (u|u) (v|v) e
    · exact congrArg Sum.inl (slot_inj (h x nx) e)
    · exact (m u v e).elim
    · exact (m v u e.symm).elim
    exact congrArg Sum.inr (slot_inj (h y ny) e)
  have k := Nat.card_le_card_of_injective _ j
  rw [Nat.card_sum] at k
  have := slot_large (h x nx)
  have := slot_large (h y ny)
  have := missing_one G
  omega

/-- In a finite group where nontrivial elements have prime order
and each cyclic subgroup is self-normalizing, all of them are
conjugate. Counting the nonidentity elements forces index one. -/
theorem finite_orbits (h : ∀ x : G, x ≠ 1 → PrimeOrbit x) :
    Nat.card G = 1 ∨ Nat.Prime (Nat.card G) := by
  rcases subsingleton_or_nontrivial G with t|t
  · exact .inl (Nat.card_eq_one_iff_unique.mpr ⟨t,inferInstance⟩)
  obtain ⟨x,nx⟩ := exists_ne (1 : G)
  have e := Nat.card_congr (Equiv.ofBijective (slot x) ⟨slot_inj (h x nx),slot_onto h nx⟩)
  have := slot_card x
  have := missing_one G
  have q : Nat.card (G ⧸ zpowers x) = 1 := by omega
  right
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (zpowers x),q,one_mul,Nat.card_zpowers]
  exact (h x nx).prime

end
end IU1077.Alphabet
