import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Finite.Basic

namespace RMatching
open Equiv
variable {J D : Type*} {H : Subgroup (Perm J)} {K : Set J} {x y z : J → D}

def fixAt (H : Subgroup (Perm J)) (K : Set J) : Subgroup (Perm J) :=
  H ⊓ fixingSubgroup (Perm J) K

theorem mem_fixAt {h : Perm J} :
    h ∈ fixAt H K ↔ h ∈ H ∧ ∀ j ∈ K, h j = j :=
  and_congr_right fun _ => mem_fixingSubgroup_iff _

def Same (H : Subgroup (Perm J)) (x y : J → D) : Prop :=
  ∃ h : H, ∀ j, y (h.val j) = x j

theorem same_refl (H : Subgroup (Perm J)) (x : J → D) : Same H x x :=
  ⟨1, fun _ => rfl⟩

theorem same_symm (e : Same H x y) : Same H y x := by
  obtain ⟨h, he⟩ := e
  exact ⟨h⁻¹, fun j => (he (h.val.symm j)).symm.trans (congrArg y (h.val.apply_symm_apply j))⟩

theorem same_trans (e : Same H x y) (f : Same H y z) : Same H x z := by
  obtain ⟨h, he⟩ := e
  obtain ⟨k, hk⟩ := f
  exact ⟨k * h, fun j => (hk (h.val j)).trans (he j)⟩

end RMatching
