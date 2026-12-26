import IU156GroupBoundary

/-! §16.3.9. The counting bound for the last row, with hosts in the variety. -/
set_option autoImplicit false
set_option warningAsError true

open scoped Cardinal
open IU.Root.Ch17.JointGroups.Boundary
universe u
namespace IU1639

/-- Count the multiplication tables of groups satisfying the given equations.
The representative of each realized code carries its own proof of those
equations. In particular this argument does not enlarge the host class. -/
theorem internal_count (E : Set (GroupWord × GroupWord)) {κ : Cardinal.{u}}
    (hk : ℵ₀ ≤ κ) :
    ∃ (I : Type u) (Y : I → Type u) (inst : ∀ i, Group (Y i)), letI := inst
      Cardinal.mk I ≤ 2 ^ κ ∧ (∀ i, Cardinal.mk (Y i) ≤ κ) ∧
      (∀ i, GroupModels E (Y i)) ∧ GroupCover κ E Y := by
  let K (S : Type u) := {s : Group S // @GroupModels E S s}
  let op (S : Type u) (s : K S) : S → S → S := letI := s.val; (· * ·)
  obtain ⟨I, Y, a, hI, hY, h⟩ := Presentations.family (K := K) op op hk
  let inst : ∀ i, Group (Y i) := fun i => (a i).val
  refine ⟨I, Y, inst, hI, hY, fun i => (a i).property, ?_⟩
  intro S s hS hE
  obtain ⟨i, e, he, _⟩ := h S ⟨s, hE⟩ hS
  exact ⟨i, MonoidHom.mk' e he, e.injective⟩

end IU1639
#print axioms IU1639.internal_count
