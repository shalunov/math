module
public import JointGroupsSmallDerivedUpperExact
public import JointGroupsSmallDerivedLowerExact
public import JointGroupsLocalBitArrayExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root IU.Root.Packing
noncomputable section

def SmallDerivedInternal (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : SmallDerivedCode a) (H : SmallDerivedCode b) => G.val.receives H.val) q

def SmallFourInternal (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : SmallDerivedFourCode a) (H : SmallDerivedFourCode b) => G.val.receives H.val) q

def SmallDerivedExternal (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : SmallDerivedCode a) (H : BoundedGroup b) => G.val.receives H) q

def SmallFourExternal (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : SmallDerivedFourCode a) (H : BoundedGroup b) => G.val.receives H) q

theorem smallDerived_covers_iff {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (q : Cardinal.{u}) :
    let A := ArrayCover 2 a b Bitslot.{u} q
    (SmallDerivedInternal a b q ↔ A) ∧ (SmallDerivedExternal a b q ↔ A) ∧
      (SmallFourInternal a b q ↔ A) ∧ (SmallFourExternal a b q ↔ A) := by
  dsimp only
  have hb := ha.trans hab
  have hD : SmallDerivedInternal a b q → SmallDerivedExternal a b q :=
    cofinalAt_of_coding id Subtype.val (fun _ _ h => h) q
  have h4 : SmallFourInternal a b q → SmallFourExternal a b q :=
    cofinalAt_of_coding id Subtype.val (fun _ _ h => h) q
  have el : LocalBitCover a b q ↔ ArrayCover 2 a b Bitslot.{u} q := localBitCover_iff_arrayCover ha hab
  have hDr : SmallDerivedExternal a b q → LocalBitCover a b q :=
    cofinalAt_of_coding (bitSmallGuest ha) readPrimeHost (fun A H => readSmallDerived_guest ha A H) q
  have h4r : SmallFourExternal a b q → LocalBitCover a b q :=
    cofinalAt_of_coding (bitFourGuest ha) readPrimeHost (fun A H => readSmallDerived_guest ha A H) q
  choose askD hAskD using fun G : SmallDerivedCode a => smallDerived_guest_to_table ha hb hab G
  choose ask4 hAsk4 using fun G : SmallDerivedFourCode a => smallFour_guest_to_table ha hb hab G
  have hDu : LocalBitCover a b q → SmallDerivedInternal a b q :=
    cofinalAt_of_coding askD (twoTableHost hb) hAskD q
  have h4u : LocalBitCover a b q → SmallFourInternal a b q :=
    cofinalAt_of_coding ask4 (twoTableHostFour hb) hAsk4 q
  exact ⟨⟨fun h => el.mp (hDr (hD h)),fun h => hDu (el.mpr h)⟩,
    ⟨fun h => el.mp (hDr h),fun h => hD (hDu (el.mpr h))⟩,
    ⟨fun h => el.mp (h4r (h4 h)),fun h => h4u (el.mpr h)⟩,
    ⟨fun h => el.mp (h4r h),fun h => h4 (h4u (el.mpr h))⟩⟩

/-- A two-element derived group (15.4.5, uni:small). Both internal
and arbitrary outside host universality numbers equal u, separately
with and without the additional exponent-dividing-four law. -/
theorem small_derived_group_universality {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    let u := ArrayNumber 2 a b Bitslot.{u}
    (sInf {q | SmallDerivedInternal a b q} = u) ∧ (sInf {q | SmallDerivedExternal a b q} = u) ∧
      (sInf {q | SmallFourInternal a b q} = u) ∧ (sInf {q | SmallFourExternal a b q} = u) := by
  exact ⟨congrArg sInf (Set.ext fun q => (smallDerived_covers_iff ha hab q).1),
    congrArg sInf (Set.ext fun q => (smallDerived_covers_iff ha hab q).2.1),
    congrArg sInf (Set.ext fun q => (smallDerived_covers_iff ha hab q).2.2.1),
    congrArg sInf (Set.ext fun q => (smallDerived_covers_iff ha hab q).2.2.2)⟩

#print axioms smallDerived_covers_iff
#print axioms small_derived_group_universality
end
end IU.Root.Ch17.JointGroups
