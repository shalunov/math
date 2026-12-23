module
public import JointGroupsSmallDerivedHostExact

@[expose] public section
open scoped Cardinal commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev BitFourSource (a : Cardinal.{u}) (A : BitTable a) :=
  FourSlice (E:=SmallDivisible a) (primeRequestForm (by decide : Nat.Prime 2) A) (primeAxes_nsmul 2)

theorem bitFourSource_card {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (A : BitTable a) :
    Cardinal.mk (BitFourSource a A) ≤ a := by
  apply (Cardinal.mk_subtype_le _).trans
  exact twoPairing_size (primeRequestForm (by decide : Nat.Prime 2) A) ha
    (cyclicSum_card_le _ ha ((Cardinal.mk_subtype_le A.rows).trans_eq (Cardinal.mk_ord_toType a)))
    (cyclicSum_card_le _ ha ((Cardinal.mk_subtype_le A.cols).trans_eq (Cardinal.mk_ord_toType a)))
    (smallDivisible_card ha).le

def bitFourGuest {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (A : BitTable a) : SmallDerivedFourCode a :=
  let h := bitFourSource_card ha A
  ⟨normalGroup _ h,⟨normalGroup_smallDerived h (fourSlice_derived_card _ (primeAxes_nsmul 2)),
    normalGroup_four h (fourSlice_exponent _ (primeAxes_nsmul 2) (primeAxes_nsmul 2))⟩⟩

def bitSmallGuest {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (A : BitTable a) : SmallDerivedCode a :=
  ⟨(bitFourGuest ha A).val,(bitFourGuest ha A).property.1⟩

theorem readSmallDerived_guest {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (A : BitTable a) (H : BoundedGroup b)
    (h : (bitFourGuest ha A).val.receives H) :
    TableReceives A (readPrimeHost H) := by
  let hp : Nat.Prime 2 := by decide
  let : Group H.verts := H.group
  let : Group (bitFourGuest ha A).val.verts := (bitFourGuest ha A).val.group
  let : Group (normalGroup (BitFourSource a A) (bitFourSource_card ha A)).verts :=
    (normalGroup _ (bitFourSource_card ha A)).group
  let e := two_to_four_slice (E:=SmallDivisible a) (primeRequestForm hp A) (primeAxes_nsmul 2)
  let f := (h.choose.comp (normalGroupIso (bitFourSource_card ha A)).toMonoidHom).comp e
  have hf : Function.Injective f := (h.choose_spec.comp (normalGroupIso (bitFourSource_card ha A)).injective).comp
    (two_to_four_injective _ _)
  refine ⟨⟨fun i => f (primeRequestRow hp A i),hf.comp (primeRequestRow_injective hp A)⟩,
    ⟨fun j => f (primeRequestCol hp A j),hf.comp (primeRequestCol_injective hp A)⟩,fun i j => ?_⟩
  apply ULift.ext
  change decide (⁅f (primeRequestRow hp A i),f (primeRequestCol hp A j)⁆ ≠ 1) = (A.val i j).down
  have hI : ⁅f (primeRequestRow hp A i),f (primeRequestCol hp A j)⁆ ≠ 1 ↔ (A.val i j).down = true := by
    rw [← map_commutatorElement,← map_one f]
    exact (not_congr hf.eq_iff).trans (primeRequestCommutator hp A i j)
  cases hv : (A.val i j).down <;> simp [hI,hv]

#print axioms readSmallDerived_guest
end
end IU.Root.Ch17.JointGroups
