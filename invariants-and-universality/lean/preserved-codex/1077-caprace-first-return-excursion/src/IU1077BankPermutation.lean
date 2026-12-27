import IU1077OccurrenceReadback
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- The original partial bank involution, extended by fixing each free site. -/
def bankAction (i : D.Occ) : D.Occ := (D.bankMate i).getD i

theorem bankAction_twice (i : D.Occ) : D.bankAction (D.bankAction i) = i := by
  cases e : D.bankMate i with
  | none =>
    have h : D.bankAction i = i := by rw [bankAction,e]; rfl
    exact (congrArg D.bankAction h).trans h
  | some j =>
    have h : D.bankAction i = j := by rw [bankAction,e]; rfl
    rw [h,bankAction,(D.bank_partial i j e).2]
    rfl

def B : Equiv.Perm D.Occ where
  toFun := D.bankAction
  invFun := D.bankAction
  left_inv := D.bankAction_twice
  right_inv := D.bankAction_twice

theorem B_some {i j : D.Occ} (e : D.bankMate i = some j) :
    D.B i = j ∧ D.B j = i ∧ i ≠ j ∧ D.Stroke .bank i j ∧ D.StemOcc i ∧ D.StemOcc j := by
  obtain ⟨ne,rev⟩ := D.bank_partial i j e
  refine ⟨?_,?_,ne,(D.bank_some i j).mp e,(D.bank_defined i).mp ⟨j,e⟩,
    (D.bank_defined j).mp ⟨i,rev⟩⟩
  · change (D.bankMate i).getD i = j
    rw [e]; rfl
  change (D.bankMate j).getD j = i
  rw [rev]; rfl

theorem B_fixed (i : D.Occ) : D.B i = i ↔ D.bankMate i = none := by
  cases e : D.bankMate i with
  | none =>
    change (D.bankMate i).getD i = i ↔ _
    rw [e]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some j =>
    rw [(D.B_some e).1]
    exact ⟨fun he => ((D.bank_partial i j e).1 he.symm).elim,fun he => by cases he⟩

theorem B_free (i : D.Occ) : D.B i = i ↔ D.FreeOcc i := by
  rw [D.B_fixed,D.bank_none,D.free_iff_site]

theorem B_site (a : D.Address) : D.B (D.site a) = D.site a :=
  (D.B_free _).mpr (D.site_free a)

theorem B_stem (i : D.Occ) : D.B i ≠ i ↔ D.StemOcc i := by
  rw [ne_eq,D.B_fixed,← D.bank_defined]
  cases D.bankMate i <;> simp

theorem B_lookup (i : D.Occ) : D.bankMate i = some (D.B i) ↔ D.StemOcc i := by
  refine ⟨fun h => (D.B_some h).2.2.2.2.1,fun h => ?_⟩
  obtain ⟨j,e⟩ := (D.bank_defined i).mpr h
  rw [(D.B_some e).1,e]

/-- One raw crossing and the optional bank crossing, on all original occurrences. -/
def J : Equiv.Perm D.Occ := D.rawMate.trans D.B

theorem J_read (i : D.Occ) : D.J i = D.B (D.rawMate i) ∧
    D.J.symm i = D.rawMate (D.B i) := ⟨rfl,rfl⟩

theorem J_hop {i j k : D.Occ} (r₁ : D.Stroke .raw i j) (b : D.Stroke .bank j k) :
    D.J i = k := by
  rw [(D.J_read i).1,(D.rawMate_eq i j).mpr r₁]
  exact (D.B_some ((D.bank_some j k).mpr b)).1

theorem J_free (i : D.Occ) : D.FreeOcc (D.J i) ↔ D.FreeOcc (D.rawMate i) := by
  rw [← D.B_free,← D.B_free,(D.J_read i).1,D.B.injective.eq_iff]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
