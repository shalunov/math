module
public import IU156SmallSpecs
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Exponent

/-! Corollary 15.6.3. Read the commutator and power tests in
Mathlib's numerical conventions for nilpotency class and exponent. -/
@[expose] public section
open Subgroup
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Small

theorem Three.nil {G : Type u} [Group G] (h : Three G) :
    Group.nilpotencyClass G = 3 := by
  have h3 : upperCentralSeries G 3 = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact h.1 x
  let : Group.IsNilpotent G := ⟨3,h3⟩
  apply le_antisymm (upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp h3)
  apply Nat.lt_of_not_ge
  intro hle
  have h2 : upperCentralSeries G 2 = ⊤ :=
    upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hle
  obtain ⟨x,y,z,hne⟩ := h.2
  have hx : x ∈ upperCentralSeries G 2 := h2.symm ▸ mem_top x
  exact hne (mem_upperCentralSeries_succ_iff.mp
    (mem_upperCentralSeries_succ_iff.mp hx y) z)

theorem Exact.exp {G : Type u} [Group G] {m : ℕ} (h : Exact m G) :
    Monoid.exponent G = m := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr h.1)
  obtain ⟨x,hx⟩ := h.2
  exact hx ▸ Monoid.order_dvd_exponent x

#print axioms Three.nil
#print axioms Exact.exp
end IU.Root.Ch17.JointGroups.Boundary.Small
