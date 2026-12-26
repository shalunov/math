import Hosts1645
import GroupGuest1645
import TensorGuest1645

/-! §16.4.5, uni:jump, lines 3720–3740. All four constructions for
the same complete Boolean algebra, then the original spectrum assembly. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU1645
open Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}}

theorem algebraProducer (h : GCH.{u}) (hk : κ = host) : AlgebraProducer κ := by
  have t := (decoderSpectrum h hk).forcing.transfer
  intro a ha hak
  exact {
    tensorHost := fun hsmall seq _ => tensorHost ha hak hsmall t.size t.count seq
    groupHost := fun hsmall seq => groupHost ha hak hsmall t.size t.count seq
    tensorGuest := fun _ _ => tensorGuest ha
    groupGuest := fun _ => groupGuest ha
  }

/-- A change of spectrum at a fixed host. -/
theorem jump (h : GCH.{u}) (hk : κ = host) : Jump κ :=
  jump_of_algebra h hk (algebraProducer h hk)

/-- The literal instance with the host cardinal substituted. -/
theorem uni_jump (h : GCH.{u}) : Jump (ℵ_ ω₁ : Cardinal.{u}) :=
  jump h rfl

end IU1645

#check IU1645.jump
#check IU1645.uni_jump
#print axioms IU1645.algebraProducer
#print axioms IU1645.jump
#print axioms IU1645.uni_jump
