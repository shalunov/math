import IUPrinted15127ActualD8Order32CentralProductExactHornCountermodel
import IUPrinted15127ActualD8SingleHornCountingByInternalPresentations
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.NormNum

open scoped Cardinal

namespace InvariantsUniversality.OneHornD8

open IU.Root.Ch17.JointGroups

universe u
noncomputable section

def actualD8OriginalHornMember : ActualD8HornCarrier.{u} := by
  let e : ULift.{u} ActualD8 ≃ ActualD8 := Equiv.ulift
  let g : Group (ULift.{u} ActualD8) := e.group
  let j : @MulEquiv (ULift.{u} ActualD8) ActualD8 g.toMul _ := e.mulEquiv
  have hId : SatisfiesActualD8GroupIdentities ActualD8 := fun _ _ h=>h
  have hH : SatisfiesActualElevenMaskHorn ActualD8 :=
    actualD8_satisfies_original_eleven_mask_Horn
  exact @ActualD8HornCarrier.mk (ULift.{u} ActualD8) g
    (@originalD8Identities_transport.{0,u} ActualD8 (ULift.{u} ActualD8) _ g j.symm hId)
    (@originalOneHorn_transport.{0,u} ActualD8 (ULift.{u} ActualD8) _ g j.symm hH)

/-- No group identity is added to the ambient equational variety:
the actual D₈ remains in the one-Horn subclass. -/
theorem actualD8_single_Horn_keeps_same_group_identities (n : ℕ) (w : FreeGroup (Fin n)) :
    (∀ G : ActualD8HornCarrier.{u},∀ a : Fin n→G.Carrier,FreeGroup.lift a w=1) ↔
      (∀ a : Fin n→ActualD8,FreeGroup.lift a w=1) := by
  constructor
  · intro h
    let K : ActualD8HornCarrier.{u} := actualD8OriginalHornMember
    let e : ULift.{u} ActualD8 ≃ ActualD8 := Equiv.ulift
    let j : K.Carrier ≃* ActualD8 := e.mulEquiv
    intro a
    let v : Fin n→K.Carrier := j.symm ∘ a
    have h₁ : j (FreeGroup.lift v w)=1 := (congrArg j (h K v)).trans (map_one j)
    have h₂ : j (FreeGroup.lift v w)=FreeGroup.lift a w := by
      exact FreeGroup.lift_unique (f:=a) (j.toMonoidHom.comp (FreeGroup.lift v))
        (fun i=>by
          rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
          exact j.apply_symm_apply (a i)) (x:=w)
    exact h₂.symm.trans h₁
  · intro h G
    exact G.originalIdentities n w h

end
end InvariantsUniversality.OneHornD8

#print axioms InvariantsUniversality.OneHornD8.actualD8_single_Horn_keeps_same_group_identities
