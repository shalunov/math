import IU1077PureCounts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Function Subgroup Set

open Presentation FreeGroup List

open Cancellation
variable (P : Parameters)

/-- The integral read map for the first pure power subpresentation. -/
theorem power_read_injective (hp : Odd P.p.val) : Injective (read P.powerFamily) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨w,c,e⟩ := (sphere_iff P.powerFamily z.toAdd).mp hz
  have b := P.pure_one_balance hp (w.map P.fullCell)
    (by intro a h; obtain ⟨k,_,rfl⟩ := List.mem_map.mp h; exact k.idx.property)
    ((P.power_boundary w).trans c)
  have q : z.toAdd = 0 := by
    rw [←e]
    ext i
    rw [← P.power_count,b]
    rfl
  exact mem_bot.mpr (congrArg Multiplicative.ofAdd q)

def powerBasis (hp : Odd P.p.val) : Tags P.PureIndex ≃* Relations P.powerFamily :=
  MulEquiv.ofBijective _ ⟨P.power_read_injective hp,read_onto _⟩

end
end IU1077.Graded.Parameters
