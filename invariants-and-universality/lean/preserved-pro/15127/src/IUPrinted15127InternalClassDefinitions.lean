import IUPrinted15127ActualD8ExactElevenMaskHornPositiveArm
import Mathlib.SetTheory.Cardinal.Free
import JointGroupsOneIntervalExact

open scoped Cardinal

namespace InvariantsUniversality.OneHornD8

open IU.Root.Ch17.JointGroups

universe u
noncomputable section

/-- A literal group word identity uses a finite roster of variables.
Using words equal to 1 is exactly the original group equational variety. -/
def SatisfiesActualD8GroupIdentities (G : Type u) [Group G] : Prop :=
  ∀ (n : ℕ) (w : FreeGroup (Fin n)),
    (∀ v : Fin n→ActualD8,FreeGroup.lift v w=1) →
    ∀ v : Fin n→G,FreeGroup.lift v w=1

def SatisfiesActualElevenMaskHorn (G : Type u) [Group G] : Prop :=
  ∀ F : OriginalMaskFrame G,F.Antecedent → F.Conclusion

structure ActualD8HornCarrier where
  Carrier : Type u
  [instGroup : Group Carrier]
  originalIdentities : SatisfiesActualD8GroupIdentities Carrier
  originalHorn : SatisfiesActualElevenMaskHorn Carrier

attribute [instance] ActualD8HornCarrier.instGroup

def ActualD8HornCoverFamily (κ : Cardinal.{u}) {J : Type u}
    (H : J→ActualD8HornCarrier.{u}) : Prop :=
  (∀ j,#(H j).Carrier≤κ) ∧
    ∀ G : ActualD8HornCarrier.{u},#G.Carrier≤κ →
      ∃ (j : J) (e : G.Carrier →* (H j).Carrier), Function.Injective e

def ActualD8HornHostCosts (κ : Cardinal.{u}) : Set Cardinal.{u} :=
  {c | ∃ (J : Type u) (H : J→ActualD8HornCarrier.{u}),#J=c ∧ ActualD8HornCoverFamily κ H}

end
end InvariantsUniversality.OneHornD8
