module
public import JointGroupsSortedBinaryLiftExact


@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem sortedTaggedPoints_card {P : SortedOperationSignature.{u}} [Countable P.sorts]
    {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (A : SortedAddCode P b) : Cardinal.mk (RawSortedPoint A) ≤ b := by
  have hS : Cardinal.mk P.sorts ≤ b := Cardinal.mk_le_aleph0.trans hb
  let e (x : RawSortedPoint A) := (toOrdinalSlots hS x.1,x.2.val)
  have he : Function.Injective e := by
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    have hst : s = t := (toOrdinalSlots hS).injective (congrArg Prod.fst h)
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext (congrArg Prod.snd h))
  exact (Cardinal.mk_le_of_injective he).trans (IU.Root.Packing.slot_card_pair hb
    (Cardinal.mk_ord_toType b).le (Cardinal.mk_ord_toType b).le)

section Index
variable {P : SortedOperationSignature.{u}} [Countable P.sorts] {c : Cardinal.{u}}
variable (hc : ℵ₀ ≤ c) (H : SortedAddCode P c)

def sortedRetainedIndex : RawSortedPoint H ↪ c.ord.ToType :=
  toOrdinalSlots (sortedTaggedPoints_card hc H)

variable {b : Cardinal.{u}} (S : SmallSubset c.ord.ToType b)

def sortedRetainedSeed : Set (RawSortedPoint H) := sortedRetainedIndex hc H ⁻¹' S.val

theorem sortedRetainedSeed_card : Cardinal.mk (sortedRetainedSeed hc H S) ≤ b :=
  (Cardinal.mk_preimage_of_injective _ _ (sortedRetainedIndex hc H).injective).trans S.property

variable [Countable P.Sym]

def sortedRetainedGroupHost (hb : ℵ₀ ≤ b) : SortedAddCode P b :=
  if h : Nonempty P.sorts then
    let s := h.some
    letI := (H.carrier s).agroup
    normalizedGeneratedCode hb H ⟨s,0⟩ (sortedRetainedSeed hc H S) (sortedRetainedSeed_card hc H S)
  else
    letI : IsEmpty P.sorts := not_nonempty_iff.mp h
    emptySortedAddCode P b

end Index

section Images
variable {P : SortedOperationSignature.{u}} [Countable P.sorts] {a b c : Cardinal.{u}}
variable (ha : ℵ₀ ≤ a) (hc : ℵ₀ ≤ c) (A : SortedAddCode P a) (H : SortedAddCode P c)
local instance interpTrimGuestGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
local instance interpTrimHostGroup (s : P.sorts) : AddCommGroup (H.carrier s).verts := (H.carrier s).agroup

def chosenSortedPureMap (h : SortedPureReceives A H) (s : P.sorts) :
    (A.carrier s).verts →ₗ[ℤ] (H.carrier s).verts := h.choose s

def chosenSortedPureImage (h : SortedPureReceives A H) : Set c.ord.ToType :=
  Set.range (fun p : RawSortedPoint A =>
    sortedRetainedIndex hc H ⟨p.1,chosenSortedPureMap A H h p.1 p.2⟩)

include ha in
theorem chosenSortedPureImage_card (h : SortedPureReceives A H) :
    Cardinal.mk (chosenSortedPureImage hc A H h) ≤ a :=
  Cardinal.mk_range_le.trans (sortedTaggedPoints_card ha A)

def sortedRequestImage : SmallSubset c.ord.ToType a :=
  if h : SortedPureReceives A H then ⟨chosenSortedPureImage hc A H h,chosenSortedPureImage_card ha hc A H h⟩
  else ⟨∅,by simp⟩

theorem sortedRetainedGroupHost_receives [Countable P.Sym] (hb : ℵ₀ ≤ b)
    (S : SmallSubset c.ord.ToType b) (h : SortedPureReceives A H) (hS : (sortedRequestImage ha hc A H).val ⊆ S.val) :
    SortedPureReceives A (sortedRetainedGroupHost hc H S hb) := by
  by_cases hp : Nonempty P.sorts
  · simp only [sortedRetainedGroupHost,dite_eq_left hp]
    apply pure_guest_into_generated_code hb H _ _ _ A (chosenSortedPureMap A H h) h.choose_spec.1 h.choose_spec.2
    intro s x
    apply hS
    have hU : sortedRequestImage ha hc A H =
        ⟨chosenSortedPureImage hc A H h,chosenSortedPureImage_card ha hc A H h⟩ := by
      unfold sortedRequestImage
      exact dite_eq_left h
    rw [hU]
    exact ⟨⟨s,x⟩,rfl⟩
  · simp only [sortedRetainedGroupHost,dite_eq_right hp]
    let : IsEmpty P.sorts := not_nonempty_iff.mp hp
    exact emptySortedAddCode_receives A
end Images

#print axioms sortedRetainedGroupHost_receives
end
end IU.Root.Ch17.JointGroups
