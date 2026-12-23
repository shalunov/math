module
public import JointGroupsSortedSignatureExact

@[expose] public section
open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev FreeSortedCarrier (I : Type u) := ⨁ _ : I, IntCyclic 0

theorem intCyclicOne_zero_nonzero : intCyclicOne 0 ≠ 0 := by
  intro h
  have h0 := (QuotientAddGroup.eq_zero_iff (1 : ℤ)).mp h
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h0
  simp at hz

def freeSortedUnit {I : Type u} (x : I) : FreeSortedCarrier I :=
  DirectSum.of (fun _ : I => IntCyclic 0) x (intCyclicOne 0)

theorem freeSortedUnit_injective {I : Type u} : Function.Injective (@freeSortedUnit I) := by
  intro x y h
  by_contra hne
  have h0 := congrArg (fun w : FreeSortedCarrier I => w x) h
  unfold freeSortedUnit at h0
  rw [DirectSum.of_eq_same,DirectSum.of_eq_of_ne y x _ hne] at h0
  exact intCyclicOne_zero_nonzero h0

theorem freeSortedCarrier_card {I : Type u} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (h : Cardinal.mk I ≤ a) :
    Cardinal.mk (FreeSortedCarrier I) ≤ a := cyclicSum_card_le _ ha h

section FreeOperations
variable {S : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedSetCode S a)
variable (ha : ℵ₀ ≤ a)

include ha in
theorem freeSort_size (s : S.sorts) : Cardinal.mk (FreeSortedCarrier (A.carrier s)) ≤ a :=
  freeSortedCarrier_card ha ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a))

theorem freeSort_extension (f : S.Sym) :
    ∃ t : MultilinearMap ℤ (fun i => FreeSortedCarrier (A.carrier (S.input f i)))
        (FreeSortedCarrier (A.carrier (S.output f))),
      ∀ x, t (fun i => freeSortedUnit (x i)) = freeSortedUnit (A.operate f x) := by
  obtain ⟨g,hg⟩ := finite_multicyclic_extend (S.arity f) (fun i => A.carrier (S.input f i))
    (fun _ _ => 0) (fun x => freeSortedUnit (A.operate f x)) (fun _ _ => zero_zsmul _)
  exact ⟨g,hg⟩

def freeSortedAddCode : SortedAddCode S a :=
  letI : ∀ s, AddCommGroup (normalAnyAb (freeSort_size A ha s)).verts :=
    fun s => (normalAnyAb (freeSort_size A ha s)).agroup
  ⟨fun s => normalAnyAb (freeSort_size A ha s),fun f =>
    (normLinear (freeSort_size A ha (S.output f))).toLinearMap.compMultilinearMap
      ((freeSort_extension A f).choose.compLinearMap (fun i =>
        (normLinear (freeSort_size A ha (S.input f i))).symm.toLinearMap))⟩

theorem freeSortedAddCode_decodes {b : Cardinal.{u}} (H : SortedAddCode S b)
    (h : SortedOrdinaryReceives (freeSortedAddCode A ha) H) :
    SortedSetReceives A H.forget := by
  let : ∀ s, AddCommGroup (H.carrier s).verts := fun s => (H.carrier s).agroup
  let : ∀ s, AddCommGroup ((freeSortedAddCode A ha).carrier s).verts :=
    fun s => ((freeSortedAddCode A ha).carrier s).agroup
  let : ∀ s, AddCommGroup (normalAnyAb (freeSort_size A ha s)).verts :=
    fun s => (normalAnyAb (freeSort_size A ha s)).agroup
  obtain ⟨e,he,hm⟩ := h
  let l (s : S.sorts) (x : A.carrier s) := e s (normLinear (freeSort_size A ha s) (freeSortedUnit x))
  refine ⟨fun s => ⟨l s,(he s).comp ((normLinear (freeSort_size A ha s)).injective.comp
    freeSortedUnit_injective)⟩,fun f x => ?_⟩
  have hx := hm f (fun i => normLinear (freeSort_size A ha (S.input f i)) (freeSortedUnit (x i)))
  change H.operate f (fun i => l (S.input f i) (x i)) =
    e (S.output f) (normLinear (freeSort_size A ha (S.output f)) ((freeSort_extension A f).choose
      (fun i => (normLinear (freeSort_size A ha (S.input f i))).symm
        ((normLinear (freeSort_size A ha (S.input f i))) (freeSortedUnit (x i)))))) at hx
  simp only [LinearEquiv.symm_apply_apply,(freeSort_extension A f).choose_spec] at hx
  exact hx
end FreeOperations

theorem sorted_set_le_sorted_pure {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (q : Cardinal.{u}) :
    SortedPureCover S a b q → SortedSetCover S a b q :=
  cofinalAt_of_coding (fun A => freeSortedAddCode A ha) SortedAddCode.forget
    (fun A H h => freeSortedAddCode_decodes A ha H h.toOrdinary) q

theorem sorted_set_le_sorted_ordinary {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (q : Cardinal.{u}) :
    SortedOrdinaryCover S a b q → SortedSetCover S a b q :=
  cofinalAt_of_coding (fun A => freeSortedAddCode A ha) SortedAddCode.forget
    (fun A H => freeSortedAddCode_decodes A ha H) q

#print axioms sorted_set_le_sorted_pure
#print axioms sorted_set_le_sorted_ordinary
end
end IU.Root.Ch17.JointGroups
