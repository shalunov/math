import FirstJump.AD
import FirstJump.SingletonInternal
import FirstJump.SimulationInternal

/-! Distinct client. Check the quantifiers directly, without a lifting function. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
namespace FirstJump.InternalClient
universe u

theorem forward (M : Model.{u}) (a : AD M) (d : DC M) (F : Real M → M.obj)
    (p : ∃ b, ∀ x, TLe b x → ∃ y, F x = degree y ∧ TLe (jump x) y) :
    ∀ b, ∃ x, TLe b x ∧ ∃ y r, F x = degree y ∧ MartinLof x r ∧ TLe r (jump x) ∧ TLe r y :=
  FirstJump.Internal.jump_shared a d p

theorem singleton (M : Model.{u}) (x z : Real M) (a : Fn M) (W : Real M)
    (c : Computes (bit x) a) (e : ∀ j w, Mark W j w ↔ ∃ t, a (cp j t) = cp 1 w)
    (p : ∀ r, ¬ OpenAt W 0 r ↔ r = z) : TLe z x :=
  FirstJump.RecoveryInternal.compute_open c e p

#check FirstJump.Internal.ADTheorem
#check FirstJump.Internal.ADInterval
#check FirstJump.Internal.nonbase_tested
#check FirstJump.Internal.interval_cases
#check FirstJump.AttainmentInternal.select_and_read
#check FirstJump.SimulationInternal.nested_exact
#check FirstJump.RecoveryInternal.jump_of_open
#check FirstJump.Internal.prescribed_witness
#print axioms forward
#print axioms singleton
#print axioms FirstJump.Internal.nonbase_tested
#print axioms FirstJump.Internal.interval_cases
#print axioms FirstJump.AttainmentInternal.select_and_read
#print axioms FirstJump.SimulationInternal.nested_exact
#print axioms FirstJump.RecoveryInternal.jump_of_open
#print axioms FirstJump.Internal.prescribed_witness
end FirstJump.InternalClient
