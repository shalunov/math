import IU1077OccurrenceBlocks
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The mate is the unique actual raw neighbor in the checked lookup. -/
def rawNeighbor (i : D.Occ) := (D.raw_total i).exists.choose

theorem rawNeighbor_read (i : D.Occ) : D.Stroke .raw i (D.rawNeighbor i) :=
  (D.raw_total i).exists.choose_spec

theorem rawNeighbor_twice (i : D.Occ) : D.rawNeighbor (D.rawNeighbor i) = i :=
  (D.rawNeighbor_read _).unique (D.rawNeighbor_read i).symm

def rawMate : Equiv.Perm D.Occ where
  toFun := D.rawNeighbor
  invFun := D.rawNeighbor
  left_inv := D.rawNeighbor_twice
  right_inv := D.rawNeighbor_twice

theorem rawMate_read (i : D.Occ) :
    D.Stroke .raw i (D.rawMate i) ∧ D.port (D.rawMate i) = mate (D.port i) ∧
    D.rawMate (D.rawMate i) = i ∧ D.rawMate.symm i = D.rawMate i ∧ D.rawMate i ≠ i :=
  ⟨D.rawNeighbor_read i,D.rawNeighbor_read i,D.rawNeighbor_twice i,rfl,
    (RawStep.ne (D.rawNeighbor_read i)).symm⟩

theorem rawMate_eq (i j : D.Occ) : D.rawMate i = j ↔ D.Stroke .raw i j := by
  constructor
  · rintro rfl
    exact (D.rawMate_read i).1
  exact fun h => (D.rawMate_read i).1.unique h

def T : Equiv.Perm D.Occ := D.rawMate.trans D.blockNext

theorem T_read (i : D.Occ) :
    D.T i = D.blockNext (D.rawMate i) ∧
    D.T.symm i = D.rawMate (D.blockNext.symm i) := ⟨rfl,rfl⟩

theorem T_step {i j : D.Occ} (h : D.Stroke .raw i j) : D.T i = D.blockNext j := by
  rw [(D.T_read i).1,(D.rawMate_eq i j).mpr h]

/-- These generators retain changes of occurrence at the very same
local cut even when the occurrences are distinct. -/
inductive OccurrenceMove : D.Occ → D.Occ → Prop
  | turn (i : D.Occ) : OccurrenceMove i (D.T i)
  | same {i j : D.Occ} : D.normalBefore i = D.normalBefore j → OccurrenceMove i j

theorem occurrenceMove_iff (i j : D.Occ) :
    D.OccurrenceMove i j ↔ j = D.T i ∨ D.normalBefore i = D.normalBefore j := by
  constructor
  · intro h
    cases h with
    | turn => exact .inl rfl
    | same e => exact .inr e
  rintro (rfl|e)
  · exact .turn i
  exact .same e

theorem T_raw (i : D.Occ) : D.RawOnly (D.normalBefore i) (D.normalBefore (D.T i)) := by
  rw [(D.T_read i).1,← D.normalAfter_blockNext]
  exact .seam i (D.rawMate i) (D.rawMate_read i).1

theorem moves_raw {i j : D.Occ} (h : Relation.EqvGen D.OccurrenceMove i j) :
    Relation.EqvGen D.RawOnly (D.normalBefore i) (D.normalBefore j) := by
  induction h with
  | rel _ _ e =>
    cases e with
    | turn => exact .rel _ _ (D.T_raw _)
    | same k => rw [k]; exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
