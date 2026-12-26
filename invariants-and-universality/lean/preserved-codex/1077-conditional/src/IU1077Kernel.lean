import IU1077Mean
import IU1077Witness

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Subgroup

theorem kernel_averages (J D : Type) [Group J] [Group D] :
    Averages (witnessMap J D).ker := by
  let A := (witnessMap J D).ker
  let p := Wr.top.domRestrict A
  apply extension_averages p.rangeRestrict p.rangeRestrict_surjective
  · apply abelian_averages
    intro a b
    have he (k : p.rangeRestrict.ker) : k.val.val = Wr.light k.val.val.left :=
      Wr.ext rfl (congrArg (Subtype.val : p.range → Cover.U J × D)
        (MonoidHom.mem_ker.mp k.property))
    apply Subtype.ext
    apply Subtype.ext
    change a.val.val * b.val.val = b.val.val * a.val.val
    rw [he a, he b, ← Wr.light_add, ← Wr.light_add, add_comm]
  apply abelian_averages
  have hc (k : A) : k.val.right ∈ center (Cover.U J × D) := by
    have h : (Cover.π J k.val.right.1,k.val.right.2) = (1 : J × D) :=
      MonoidHom.mem_ker.mp k.property
    rw [Subgroup.center_prod]
    exact ⟨Cover.central (MonoidHom.mem_ker.mpr (congrArg Prod.fst h)),
      (show k.val.right.2 = 1 from congrArg Prod.snd h).symm ▸ (center D).one_mem⟩
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  exact Subtype.ext (mem_center_iff.mp (hc b) a.val.right)

end
end IU1077
