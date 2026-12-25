import IUGregoryActualRawFiniteBijection

open Set Function
open scoped Classical
namespace InvariantsUniversality.GregoryFragment

namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)
include H

theorem raw_num_mem_num_iff (a b : ℕ) : rawMem E (nums a) (nums b) ↔ a<b := by
  rw [H.member_nat_iff]
  exact ⟨fun ⟨k,h,e⟩ => (H.nat_injective e).symm ▸ h,fun h => ⟨a,h,rfl⟩⟩

noncomputable def rawNumeralMembersEquiv (a : ℕ) :
    Fin a ≃ RawFiniteMembers (rawMem E) (nums a) := by
  let f (i : Fin a) : RawFiniteMembers (rawMem E) (nums a) :=
    ⟨nums i.val,(H.raw_num_mem_num_iff i.val a).mpr i.isLt⟩
  refine Equiv.ofBijective f ⟨?_ ,?_⟩
  · intro i j eq
    exact Fin.ext (H.nat_injective (congrArg Subtype.val eq))
  · intro z
    obtain ⟨k,hk,e⟩ := H.member_nat_iff.mp z.property
    exact ⟨⟨k,hk⟩,Subtype.ext e.symm⟩

end OmegaStandard

end InvariantsUniversality.GregoryFragment
