import IU1077TorsionBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

theorem stage_eq {M : Stage} (e : L.N = M.N) : L = M := by
  cases L
  cases M
  congr

theorem add_killed (x : L.Q) (e : x = 1) : L.add {x} = L := by
  apply stage_eq
  refine le_antisymm ?_ (L.le_add _)
  intro u k
  have j : normalClosure ({x} : Set L.Q) ≤ ⊥ :=
    normalClosure_le_normal (singleton_subset_iff.mpr (mem_bot.mpr e))
  exact (QuotientGroup.eq_one_iff _).mp (mem_bot.mp (j k))

theorem add_insert (R : Set L.Q) (z : L.Q) :
    (L.add R).add {L.next R z} = L.add (insert z R) := by
  apply stage_eq
  let f := L.next R
  have incl : normalClosure R ≤ normalClosure (insert z R) :=
    normalClosure_mono (Set.subset_insert _ _)
  apply le_antisymm
  · intro u hu
    change f (L.π u) ∈ normalClosure ({f z} : Set (L.add R).Q) at hu
    have e : ({f z} : Set (L.add R).Q) = f '' {z} := (Set.image_singleton ..).symm
    rw [e,← Subgroup.map_normalClosure _ _ (L.next_onto R)] at hu
    obtain ⟨v,hv,eq⟩ := hu
    have g : v⁻¹*L.π u ∈ (L.next R).ker :=
      MonoidHom.mem_ker.mpr (by change f _ = 1; rw [map_mul,map_inv,eq,inv_mul_cancel])
    rw [Level.next_ker] at g
    have j : v ∈ normalClosure (insert z R) :=
      normalClosure_mono (Set.singleton_subset_iff.mpr (Set.mem_insert z R)) hv
    change L.π u ∈ normalClosure (insert z R)
    simpa only [mul_inv_cancel_left] using mul_mem j (incl g)
  have j : normalClosure (insert z R) ≤ (normalClosure {f z}).comap f := by
    apply normalClosure_le_normal
    rintro u (rfl|k)
    · exact subset_normalClosure (show f u ∈ ({f u} : Set _) from rfl)
    change f u ∈ normalClosure {f z}
    rw [show f u = 1 from L.kills k]
    exact one_mem _
  exact fun _ hg => j hg

end
end IU1077.Cap.Filling
