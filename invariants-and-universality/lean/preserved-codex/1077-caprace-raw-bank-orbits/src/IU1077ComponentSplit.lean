import IU1077OrbitParity
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

def jOrbit (i : D.Occ) : Set D.Occ := {j | D.J.SameCycle i j}

def rawBankComponent (i : D.Occ) : Set D.Occ := {j | Relation.EqvGen D.RawBank i j}

theorem orbit_self (i : D.Occ) : i ∈ D.jOrbit i := Equiv.Perm.SameCycle.rfl

theorem rawBank_union (i : D.Occ) :
    D.rawBankComponent i = D.jOrbit i ∪ D.jOrbit (D.rawMate i) :=
  Set.ext (D.rawBank_iff_cycles i)

theorem raw_image (i : D.Occ) : D.rawMate '' D.jOrbit i = D.jOrbit (D.rawMate i) := by
  apply Set.ext
  intro j
  constructor
  · rintro ⟨k,h,rfl⟩
    exact D.raw_cycle h
  intro h
  exact ⟨D.rawMate j,(D.raw_cycle_swap i j).mp h,(D.rawMate_read j).2.2.1⟩

theorem raw_image_back (i : D.Occ) : D.rawMate '' D.jOrbit (D.rawMate i) = D.jOrbit i := by
  rw [D.raw_image,(D.rawMate_read i).2.2.1]

theorem orbit_invariant_iff (i : D.Occ) :
    D.rawMate '' D.jOrbit i = D.jOrbit i ↔ ∃ j ∈ D.jOrbit i, D.FreeOcc j := by
  refine Iff.trans ?_ (D.reflected_iff_free i)
  rw [D.raw_image]
  constructor
  · intro h
    show D.rawMate i ∈ D.jOrbit i
    rw [← h]
    exact D.orbit_self _
  intro h
  exact Set.ext fun _ => ⟨fun e => h.trans e,fun e => h.symm.trans e⟩

theorem component_free_iff (i : D.Occ) :
    (∃ j ∈ D.rawBankComponent i, D.FreeOcc j) ↔ D.J.SameCycle i (D.rawMate i) := by
  constructor
  · rintro ⟨j,h,fj⟩
    rcases (D.rawBank_iff_cycles i j).mp h with e|e
    · exact D.free_reflection e fj
    have g := D.free_reflection e fj
    rw [(D.rawMate_read i).2.2.1] at g
    exact g.symm
  intro h
  obtain ⟨j,e,fj⟩ := (D.reflected_iff_free i).mp h
  exact ⟨j,D.cycle_rawBank e,fj⟩

theorem component_single_iff (i : D.Occ) :
    D.rawBankComponent i = D.jOrbit i ↔ ∃ j ∈ D.rawBankComponent i, D.FreeOcc j := by
  rw [D.component_free_iff]
  constructor
  · intro h
    show D.rawMate i ∈ D.jOrbit i
    rw [← h]
    exact D.rawBank_raw i
  intro h
  apply Set.ext
  intro j
  rw [D.rawBank_union,Set.mem_union]
  exact ⟨fun e => e.elim id (fun g => h.trans g),Or.inl⟩

theorem component_double_iff (i : D.Occ) :
    Disjoint (D.jOrbit i) (D.jOrbit (D.rawMate i)) ↔
    ¬ ∃ j ∈ D.rawBankComponent i, D.FreeOcc j := by
  rw [D.component_free_iff,Set.disjoint_left]
  constructor
  · exact fun h e => h e (D.orbit_self _)
  intro h j e g
  change D.J.SameCycle i j at e
  change D.J.SameCycle (D.rawMate i) j at g
  exact h (e.trans g.symm)

theorem component_two_orbits (i : D.Occ)
    (h : ¬ ∃ j ∈ D.rawBankComponent i, D.FreeOcc j) :
    D.rawBankComponent i = D.jOrbit i ∪ D.jOrbit (D.rawMate i) ∧
    Disjoint (D.jOrbit i) (D.jOrbit (D.rawMate i)) ∧
    D.jOrbit i ≠ D.jOrbit (D.rawMate i) ∧
    D.rawMate '' D.jOrbit i = D.jOrbit (D.rawMate i) ∧
    D.rawMate '' D.jOrbit (D.rawMate i) = D.jOrbit i ∧
    ∀ j ∈ D.rawBankComponent i, D.StemOcc j := by
  have hd := (D.component_double_iff i).mpr h
  refine ⟨D.rawBank_union i,hd,?_,D.raw_image i,D.raw_image_back i,?_⟩
  · intro he
    exact Set.disjoint_left.mp hd (D.orbit_self i) (he ▸ D.orbit_self i)
  intro j hj
  exact (D.B_stem j).mp (fun e => h ⟨j,hj,(D.B_free j).mp e⟩)

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
