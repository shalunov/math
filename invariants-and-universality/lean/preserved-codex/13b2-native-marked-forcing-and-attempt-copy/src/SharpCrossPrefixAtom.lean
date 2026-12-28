import SharpCrossPrefixQuantifier
import SharpTruthFiniteSupport
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}
variable {EL ER ML MR Mk EL' ER' ML' MR' Mk' Par c d a b n : V.obj}

theorem sharp_cross_prefix_atom
    (el : ∀ i, V.atPair EL c i ↔ V.atPair EL' d i)
    (er : ∀ i, V.atPair ER c i ↔ V.atPair ER' d i)
    (ml : ∀ i, V.atPair ML c i ↔ V.atPair ML' d i)
    (mr : ∀ i, V.atPair MR c i ↔ V.atPair MR' d i)
    (mk : ∀ i, V.atPair Mk c i ↔ V.atPair Mk' d i)
    (bound : sharpAtomBound V EL ER ML MR Mk c n)
    (agree : sharpAssignmentAgree V n a b) :
    sharpAtomic V EL ER ML MR Mk Par c a ↔ sharpAtomic V EL' ER' ML' MR' Mk' Par d b := by
  have fields : sharpAtomic V EL ER ML MR Mk Par c b ↔
      sharpAtomic V EL' ER' ML' MR' Mk' Par d b := by
    unfold sharpAtomic
    simp only [el,er,ml,mr,mk]
  exact (sharp_atomic_prefix bound agree).trans fields

end IU13B2.Dyadic.InternalTree.Loom
