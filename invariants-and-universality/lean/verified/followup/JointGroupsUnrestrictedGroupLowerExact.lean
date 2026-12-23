module
public import JointGroupsWeakLawfulColorGroupExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def ClassTwoDerivedExternalCover (n : ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : DerivedBoundedCode a n) (H : BoundedGroup b) => G.val.receives H) q
def ClassTwoExponentExternalCover (e : ℕ) (a b q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : ExponentBoundedCode a e) (H : BoundedGroup b) => G.val.receives H) q

theorem classTwoDerivedExternal_of_internal {n : ℕ} {a b q : Cardinal.{u}} :
    BoundedDerivedCover n a b q → ClassTwoDerivedExternalCover n a b q :=
  cofinalAt_of_coding id Subtype.val (fun _ _ h => h) q

theorem classTwoExponentExternal_of_internal {e : ℕ} {a b q : Cardinal.{u}} :
    BoundedExponentCover e a b q → ClassTwoExponentExternalCover e a b q :=
  cofinalAt_of_coding id Subtype.val (fun _ _ h => h) q

theorem exponent_has_color_order {e : ℕ} (he : 3 ≤ e) : ∃ m, 2 ≤ m ∧ m ∣ e ∧ m ∣ e.choose 2 := by
  by_cases h : 2 ∣ e
  · obtain ⟨k,hk⟩ := h
    refine ⟨k,by omega,⟨2,by omega⟩,⟨e-1,?_⟩⟩
    rw [Nat.choose_two_right,show e*(e-1) = (k*(e-1))*2 by rw [hk]; ring]
    omega
  · have h' : 2 ∣ e-1 := by omega
    obtain ⟨k,hk⟩ := h'
    refine ⟨e,by omega,dvd_rfl,⟨k,?_⟩⟩
    rw [Nat.choose_two_right,show e*(e-1) = (e*k)*2 by rw [hk]; ring]
    omega

theorem weak_cover_from_classTwoExternal {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (q : Cardinal.{u}) :
    ClassTwoExternalCover a b q → WeakArrayCover 2 a b q :=
  cofinalAt_of_coding (fun T : Array 2 a (Slot a) =>
      (⟨weakPaintGroupCode 2 T ha,normalGroup_classTwo (weakPaintGroup_card 2 T ha)
        PairingGroup.classTwo⟩ : ClassTwoCode a))
    arbitraryCommArray (fun T H h => weakPaintArray_recovers H ha le_rfl T h) q

theorem weak_cover_from_derivedExternal {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) {n : ℕ} (hn : 2 ≤ n)
    (q : Cardinal.{u}) : ClassTwoDerivedExternalCover n a b q → WeakArrayCover 2 a b q :=
  cofinalAt_of_coding (fun T : Array 2 a (Slot a) =>
      (⟨weakPaintGroupCode n T ha,normalGroup_derivedBounded (weakPaintGroup_card n T ha)
        PairingGroup.classTwo (weakPaint_derived_killed n T)⟩ : DerivedBoundedCode a n))
    arbitraryCommArray (fun T H h => weakPaintArray_recovers H ha hn T h) q

theorem weak_cover_from_exponentExternal {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) {e : ℕ} (he : 3 ≤ e)
    (q : Cardinal.{u}) : ClassTwoExponentExternalCover e a b q → WeakArrayCover 2 a b q := by
  obtain ⟨m,hm,hme,hmc⟩ := exponent_has_color_order he
  exact cofinalAt_of_coding (fun T : Array 2 a (Slot a) =>
      (⟨weakPaintGroupCode m T ha,normalGroup_exponentBounded (weakPaintGroup_card m T ha)
        PairingGroup.classTwo (weakPaint_exponent m T hme hmc)⟩ : ExponentBoundedCode a e))
    arbitraryCommArray (fun T H h => weakPaintArray_recovers H ha hm T h) q

#print axioms weak_cover_from_classTwoExternal
#print axioms weak_cover_from_derivedExternal
#print axioms weak_cover_from_exponentExternal
end
end IU.Root.Ch17.JointGroups
