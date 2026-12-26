import GACommon1645
import GASmall1645

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal
universe u

theorem groupAmbient {B : Type u} [CompleteBooleanAlgebra B]
    (a : Cardinal.{u}) (L : Law) : Nonempty (GroupAmbient B a L) :=
  groupAmbientOfSmall @smallAmbient a L

end IU1645
end

#print axioms IU1645.groupAmbient
