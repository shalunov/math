import IU1077ComponentSplit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A singleton J orbit detects two colours on the same pair of occurrences. -/
theorem J_fixed_iff (i : D.Occ) :
    D.J i = i ↔ D.bankMate i = some (D.rawMate i) := by
  constructor
  · intro h
    have hb : D.B i = D.rawMate i := by
      calc
        D.B i = D.B (D.J i) := congrArg D.B h.symm
        _ = D.rawMate i := D.bankAction_twice _
    have ne : D.B i ≠ i := hb ▸ (D.rawMate_read i).2.2.2.2
    have e := (D.B_lookup i).mpr ((D.B_stem i).mp ne)
    rwa [hb] at e
  intro h
  exact (D.B_some h).2.1

theorem J_singleton_iff (i : D.Occ) : D.jOrbit i = {i} ↔ D.J i = i := by
  constructor
  · intro h
    have e : D.J i ∈ D.jOrbit i := (Equiv.Perm.SameCycle.refl D.J i).apply_right
    rwa [h,Set.mem_singleton_iff] at e
  intro h
  apply Set.ext
  intro j
  change D.J.SameCycle i j ↔ j = i
  exact ⟨fun e => (e.eq_of_left h).symm,fun e => e.symm.sameCycle D.J⟩

theorem parallel_iff (i : D.Occ) :
    D.jOrbit i = {i} ↔ ∃ j : D.Occ, D.Stroke .raw i j ∧ D.Stroke .bank i j := by
  rw [D.J_singleton_iff,D.J_fixed_iff,D.bank_some]
  constructor
  · exact fun h => ⟨_,(D.rawMate_read i).1,h⟩
  rintro ⟨j,s,b⟩
  rw [(D.rawMate_eq i j).mpr s]
  exact b

theorem parallel_component {i j : D.Occ} (s : D.Stroke .raw i j) (b : D.Stroke .bank i j) :
    i ≠ j ∧ D.jOrbit i = {i} ∧ D.jOrbit j = {j} ∧
    D.rawBankComponent i = {i,j} ∧ D.StemOcc i ∧ D.StemOcc j ∧
    ¬ ∃ k ∈ D.rawBankComponent i, D.FreeOcc k := by
  have hi := (D.parallel_iff i).mpr ⟨j,s,b⟩
  have hj := (D.parallel_iff j).mpr ⟨i,s.symm,b.symm⟩
  obtain ⟨_,_,ne,_,si,sj⟩ := D.B_some ((D.bank_some _ _).mpr b)
  have e := (D.rawMate_eq i j).mpr s
  refine ⟨ne,hi,hj,?_,si,sj,?_⟩
  · rw [D.rawBank_union,e,hi,hj]
    exact Set.ext fun k => by simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  rw [← D.component_double_iff,e,hi,hj]
  exact Set.disjoint_left.mpr (fun _ h g => ne ((Eq.symm (Set.mem_singleton_iff.mp h)).trans
    (Set.mem_singleton_iff.mp g)))

theorem rawBank_empty (h : D.ports = []) :
    IsEmpty D.Occ ∧ IsEmpty D.Address ∧ ∀ i : D.Occ, D.rawBankComponent i = ∅ := by
  have e : IsEmpty D.Occ := (D.occurrence_empty h).1
  exact ⟨e,⟨fun a => e.false (D.site a)⟩,fun i => (e.false i).elim⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
