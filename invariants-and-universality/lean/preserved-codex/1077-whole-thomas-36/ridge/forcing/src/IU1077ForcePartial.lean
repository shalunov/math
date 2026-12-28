import IU1077ForcingAxes
import IU1077ForceInsert
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

abbrev Letter := ↥seedWords.S

def identify (M : Stage) (s : Letter) (a : Seed) :=
  M.add {M.π s.val * (M.π a)⁻¹}

def assigned (M : Stage) (H : Subgroup Seed) (u : Letter → H) (F : Finset Letter) :=
  M.add ((fun i : Letter => M.π i.val * (M.π (u i).val)⁻¹) '' (F : Set Letter))

theorem assign_more {H : Subgroup Seed} (u : Letter → H)
    {F : Finset Letter} {s : Letter} (hs : s ∉ F) (a : H) :
    assigned L H (Function.update u s a) (insert s F) =
      identify (assigned L H u F) s a.val := by
  let R := (fun i : Letter => L.π i.val * (L.π (u i).val)⁻¹) '' (F : Set Letter)
  let v := Function.update u s a
  have e : (fun i : Letter => L.π i.val * (L.π (v i).val)⁻¹) '' (F : Set Letter) = R := by
    apply Set.image_congr
    intro t ht
    have ne : t ≠ s := fun f => hs (f ▸ ht)
    rw [show v t = u t from Function.update_of_ne ne ..]
  let z := L.π s.val * (L.π a.val)⁻¹
  have l : L.next R z = (L.add R).π s.val * ((L.add R).π a.val)⁻¹ := by
    rw [show z = _ from rfl,map_mul,map_inv]
    rfl
  change assigned L H v (insert s F) = _
  unfold assigned identify
  rw [Finset.coe_insert,Set.image_insert_eq,e,show v s = a by simp [v]]
  have q := add_insert R z
  rw [l] at q
  exact q.symm

theorem assigned_empty (H : Subgroup Seed) (u : Letter → H) : assigned L H u ∅ = L := by
  rw [assigned,Finset.coe_empty,Set.image_empty]
  exact stage_eq L.unchanged

theorem full_assignment {H : Subgroup Seed} (u : Letter → H)
    [Fintype Letter] : assigned L H u Finset.univ = force L H u := by
  rw [assigned,Finset.coe_univ,Set.image_univ]
  rfl

end
end IU1077.Cap.Filling
