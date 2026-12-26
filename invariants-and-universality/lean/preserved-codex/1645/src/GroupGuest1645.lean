import GGRead1645
import Heisenberg1645

/-! §16.4.5. The group lower test for every law and all Boolean
tables, on the original piece with no loss of strength. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU1645
open Cardinal IU1631
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}

theorem groupGuestStrong (ha : ℵ₀ ≤ a) (L : Law) (A : GTKey a → B) : GroupWitness L A :=
  liftGroupTest (heisenberg ha L).some A

theorem groupGuest (ha : ℵ₀ ≤ a) (L : Law) : GroupTests B a L :=
  groupTests_of_witness (groupGuestStrong ha L)

end IU1645

#print axioms IU1645.groupGuestStrong
#print axioms IU1645.groupGuest
