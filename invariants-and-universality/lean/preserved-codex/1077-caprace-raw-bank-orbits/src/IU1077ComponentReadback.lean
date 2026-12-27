import IU1077ComponentSites
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem reflection_readback :
    D.rawMate * D.J * D.rawMate = D.J⁻¹ ∧ D.B = D.J * D.rawMate ∧
    (∀ i : D.Occ, D.rawMate (D.rawMate i) = i ∧ D.rawMate i ≠ i ∧
      (D.B i = i ↔ D.FreeOcc i)) ∧
    (∀ n : ℕ, ∀ i : D.Occ,
      D.rawMate ((D.J ^ n) i) = (D.J⁻¹ ^ n) (D.rawMate i) ∧
      D.rawMate ((D.J⁻¹ ^ n) i) = (D.J ^ n) (D.rawMate i)) ∧
    (∀ k : ℤ, ∀ i : D.Occ, D.rawMate ((D.J ^ k) i) = (D.J ^ (-k)) (D.rawMate i)) ∧
    (∀ i j : D.Occ, D.J.SameCycle (D.rawMate i) (D.rawMate j) ↔ D.J.SameCycle i j) ∧
    (∀ i : D.Occ, ∀ k : ℕ, (D.J ^ k) i = D.rawMate i →
      ∃ m : ℕ, k = 2*m+1 ∧ D.FreeOcc ((D.J ^ (m+1)) i)) :=
  ⟨D.raw_conjugates_J,D.B_eq_J_raw,
    fun i => ⟨(D.rawMate_read i).2.2.1,(D.rawMate_read i).2.2.2.2,D.B_free i⟩,
    fun n i => ⟨D.raw_forward n i,D.raw_backward n i⟩,D.raw_zpow,D.raw_cycle_iff,
    D.reflection_parity⟩

theorem raw_bank_orbits :
    (∀ i j : D.Occ, D.RawBank i j ↔ D.rawMate i = j ∨ D.bankMate i = some j) ∧
    (∀ i : D.Occ, ¬ D.RawBank i i) ∧
    (∀ i j : D.Occ, Relation.EqvGen D.RawBank i j ↔
      D.J.SameCycle i j ∨ D.J.SameCycle (D.rawMate i) j) ∧
    (∀ i : D.Occ, D.rawMate '' D.jOrbit i = D.jOrbit i ↔ ∃ j ∈ D.jOrbit i, D.FreeOcc j) ∧
    (∀ i : D.Occ, D.rawBankComponent i = D.jOrbit i ↔
      ∃ j ∈ D.rawBankComponent i, D.FreeOcc j) ∧
    (∀ i : D.Occ, Disjoint (D.jOrbit i) (D.jOrbit (D.rawMate i)) ↔
      ¬ ∃ j ∈ D.rawBankComponent i, D.FreeOcc j) ∧
    (∀ i : D.Occ, D.jOrbit i = {i} ↔ ∃ j : D.Occ, D.Stroke .raw i j ∧ D.Stroke .bank i j) ∧
    (D.ports = [] → IsEmpty D.Occ ∧ IsEmpty D.Address ∧ ∀ i : D.Occ, D.rawBankComponent i = ∅) :=
  ⟨D.rawBank_iff,D.rawBank_irrefl,D.rawBank_iff_cycles,D.orbit_invariant_iff,
    D.component_single_iff,D.component_double_iff,D.parallel_iff,D.rawBank_empty⟩

/-- The component of every actual occurrence is one reflected orbit
with its two free sites, or two disjoint stem orbits exchanged by R. -/
theorem component_dichotomy (i : D.Occ) :
    (D.rawBankComponent i = D.jOrbit i ∧ D.rawMate '' D.jOrbit i = D.jOrbit i ∧
      ∃ a : D.Address, D.site a ∈ D.rawBankComponent i ∧ D.site a ≠ D.site (D.pair a) ∧
        {j : D.Occ | j ∈ D.rawBankComponent i ∧ D.FreeOcc j} = {D.site a,D.site (D.pair a)}) ∨
    ((¬ ∃ j ∈ D.rawBankComponent i, D.FreeOcc j) ∧
      D.rawBankComponent i = D.jOrbit i ∪ D.jOrbit (D.rawMate i) ∧
      Disjoint (D.jOrbit i) (D.jOrbit (D.rawMate i)) ∧
      D.jOrbit i ≠ D.jOrbit (D.rawMate i) ∧
      D.rawMate '' D.jOrbit i = D.jOrbit (D.rawMate i) ∧
      D.rawMate '' D.jOrbit (D.rawMate i) = D.jOrbit i ∧
      ∀ j ∈ D.rawBankComponent i, D.StemOcc j) := by
  by_cases h : ∃ j ∈ D.rawBankComponent i, D.FreeOcc j
  · have one := (D.component_single_iff i).mpr h
    have inv := (D.orbit_invariant_iff i).mpr (by rw [← one]; exact h)
    obtain ⟨j,hj,fj⟩ := h
    obtain ⟨a,rfl,_⟩ := (D.free_iff_site j).mp fj
    exact .inl ⟨one,inv,a,hj,D.two_free_sites hj⟩
  exact .inr ⟨h,D.component_two_orbits i h⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
