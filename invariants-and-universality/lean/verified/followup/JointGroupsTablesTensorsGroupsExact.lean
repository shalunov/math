module
public import JointGroupsUnrestrictedGroupLowerExact
public import JointGroupsExactTorsionRestriction
public import JointGroupsBoundedInternalExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def ClassTwoInternalNumber (a b : Cardinal.{u}) : Cardinal.{u} := sInf {q | ClassTwoInternalCover a b q}
def ClassTwoExternalNumber (a b : Cardinal.{u}) : Cardinal.{u} := sInf {q | ClassTwoExternalCover a b q}
def ClassTwoDerivedInternalNumber (n : ℕ) (a b : Cardinal.{u}) : Cardinal.{u} := sInf {q | BoundedDerivedCover n a b q}
def ClassTwoDerivedExternalNumber (n : ℕ) (a b : Cardinal.{u}) : Cardinal.{u} := sInf {q | ClassTwoDerivedExternalCover n a b q}
def ClassTwoExponentInternalNumber (e : ℕ) (a b : Cardinal.{u}) : Cardinal.{u} := sInf {q | BoundedExponentCover e a b q}
def ClassTwoExponentExternalNumber (e : ℕ) (a b : Cardinal.{u}) : Cardinal.{u} := sInf {q | ClassTwoExponentExternalCover e a b q}

theorem integralRect_cover_nonempty {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    ∃ q, BoundedTensorCover 0 a b q := by
  obtain ⟨q,hq⟩ := binarySet_cover_exists hab
  have H : SortedOrdinaryCover (multiTensorSignature 2 (by decide)) a b q :=
    sortedOrdinary_cover_of_pure (sorted_pure_cover_of_binary ha hab q hq)
  exact ⟨q,multiTensorTwo_cover_iff_rect.mp ((multiTensor_cover_iff_sorted (by decide : 0 < 2)).mpr H)⟩

theorem integralRect_cover_min {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    BoundedTensorCover 0 a b (MultiTensorNumber 2 a b) := by
  let S := {q | MultiTensorCover 2 a b q}
  obtain ⟨p,hp⟩ := integralRect_cover_nonempty ha hab
  have hS : S.Nonempty := ⟨p,multiTensorTwo_cover_iff_rect.mpr hp⟩
  exact multiTensorTwo_cover_iff_rect.mp (csInf_mem hS)

theorem classTwo_numbers_always {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    WeakArrayNumber 2 a b ≤ ClassTwoExternalNumber a b ∧
    ClassTwoExternalNumber a b ≤ ClassTwoInternalNumber a b ∧ ClassTwoInternalNumber a b = MultiTensorNumber 2 a b := by
  let q := MultiTensorNumber 2 a b
  have hi := classTwoInternal_of_integral_rectangles ha hab q (integralRect_cover_min ha hab)
  have he := classTwoExternal_of_internal hi
  refine ⟨coverNumber_antitone ⟨q,he⟩ (weak_cover_from_classTwoExternal ha),
    coverNumber_antitone ⟨q,hi⟩ (fun _ h => classTwoExternal_of_internal h),?_⟩
  apply congrArg sInf
  ext q
  exact (show ClassTwoInternalCover a b q ↔ MultiTensorCover 2 a b q from
    ⟨fun h => multiTensorTwo_cover_iff_rect.mpr (classTwoInternal_reads_integral_rectangles ha hab q h),
      fun h => classTwoInternal_of_integral_rectangles ha hab q (multiTensorTwo_cover_iff_rect.mp h)⟩)

theorem classTwoDerived_numbers_closed {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hp : b ^ ℵ₀ = b) {n : ℕ} (hn : 2 ≤ n) :
    ClassTwoDerivedExternalNumber n a b = WeakArrayNumber 2 a b ∧
    ClassTwoDerivedInternalNumber n a b = WeakArrayNumber 2 a b := by
  let q := WeakArrayNumber 2 a b
  have hR := integralRect_cover_min ha hab
  rw [multiTensor_weak_eq (by decide : 0 < 2) ha hab hp] at hR
  have hi : BoundedDerivedCover n a b q :=
    (boundedDerived_tensor_covers_iff ha hab (by omega) q).mpr (bounded_rect_cover_of_integral n hR)
  have he := classTwoDerivedExternal_of_internal hi
  have hlo : q ≤ ClassTwoDerivedExternalNumber n a b :=
    coverNumber_antitone ⟨q,he⟩ (weak_cover_from_derivedExternal ha hn)
  have hmid : ClassTwoDerivedExternalNumber n a b ≤ ClassTwoDerivedInternalNumber n a b :=
    coverNumber_antitone ⟨q,hi⟩ (fun _ h => classTwoDerivedExternal_of_internal h)
  have hup : ClassTwoDerivedInternalNumber n a b ≤ q := csInf_le (OrderBot.bddBelow _) hi
  exact ⟨le_antisymm (hmid.trans hup) hlo,le_antisymm hup (hlo.trans hmid)⟩

theorem classTwoExponent_numbers_closed {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    (hp : b ^ ℵ₀ = b) {e : ℕ} (he : 3 ≤ e) :
    ClassTwoExponentExternalNumber e a b = WeakArrayNumber 2 a b ∧
    ClassTwoExponentInternalNumber e a b = WeakArrayNumber 2 a b := by
  let q := WeakArrayNumber 2 a b
  have hR := integralRect_cover_min ha hab
  rw [multiTensor_weak_eq (by decide : 0 < 2) ha hab hp] at hR
  have hi : BoundedExponentCover e a b q :=
    (boundedExponent_tensor_covers_iff ha hab (by omega) q).mpr (bounded_rect_cover_of_integral _ hR)
  have he' := classTwoExponentExternal_of_internal hi
  have hlo : q ≤ ClassTwoExponentExternalNumber e a b :=
    coverNumber_antitone ⟨q,he'⟩ (weak_cover_from_exponentExternal ha he)
  have hmid : ClassTwoExponentExternalNumber e a b ≤ ClassTwoExponentInternalNumber e a b :=
    coverNumber_antitone ⟨q,hi⟩ (fun _ h => classTwoExponentExternal_of_internal h)
  have hup : ClassTwoExponentInternalNumber e a b ≤ q := csInf_le (OrderBot.bddBelow _) hi
  exact ⟨le_antisymm (hmid.trans hup) hlo,le_antisymm hup (hlo.trans hmid)⟩

/-- Theorem 15.1.1 (uni:main): Tables, tensors and groups, with the
countable nonempty bounded-arity same-signature endpoint. -/
theorem tables_tensors_and_groups_exact {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    (∀ r : ℕ, 2 ≤ r → WeakArrayNumber r a b ≤ MultiTensorNumber r a b) ∧
    (WeakArrayNumber 2 a b ≤ ClassTwoExternalNumber a b ∧
      ClassTwoExternalNumber a b ≤ ClassTwoInternalNumber a b ∧
      ClassTwoInternalNumber a b = MultiTensorNumber 2 a b) ∧
    (b ^ ℵ₀ = b →
      (∀ r : ℕ, 2 ≤ r → MultiTensorNumber r a b = WeakArrayNumber r a b) ∧
      (ClassTwoExternalNumber a b = WeakArrayNumber 2 a b ∧ ClassTwoInternalNumber a b = WeakArrayNumber 2 a b) ∧
      (∀ e : ℕ, 3 ≤ e → ClassTwoExponentExternalNumber e a b = WeakArrayNumber 2 a b ∧
        ClassTwoExponentInternalNumber e a b = WeakArrayNumber 2 a b) ∧
      (∀ n : ℕ, 2 ≤ n → ClassTwoDerivedExternalNumber n a b = WeakArrayNumber 2 a b ∧
        ClassTwoDerivedInternalNumber n a b = WeakArrayNumber 2 a b) ∧
      (∀ (P : SortedOperationSignature.{u}) (_ : Countable P.sorts) (_ : Countable P.Sym) (r : ℕ),
        HasLargestArity P r → NoOutputReused P → SortedOrdinaryNumber P a b = WeakArrayNumber r a b)) := by
  have hG := classTwo_numbers_always ha hab
  refine ⟨fun r hr => multiTensor_weak_lower (by omega) ha hab,hG,fun hp => ?_⟩
  have hT := multiTensor_weak_eq (by decide : 0 < 2) ha hab hp
  have hI := hG.2.2.trans hT
  exact ⟨fun r hr => multiTensor_weak_eq (by omega) ha hab hp,
    ⟨le_antisymm (hG.2.1.trans_eq hI) hG.1,hI⟩,
    fun e he => classTwoExponent_numbers_closed ha hab hp he,
    fun n hn => classTwoDerived_numbers_closed ha hab hp hn,
    fun P _hs _ht _ hR hNo => (exact_no_output_reused_tensor_family P ha hab hp hR hNo).1⟩

#print axioms tables_tensors_and_groups_exact
end
end IU.Root.Ch17.JointGroups
