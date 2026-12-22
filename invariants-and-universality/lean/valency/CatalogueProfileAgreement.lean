module

public import CatalogueGuestProfiles

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N V : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) {G : SimpleGraph V} (e : G ↪g D.graph)
variable (m : Cardinal.{u} → Cardinal.{u}) (B : EntryBanks D m)
variable (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y) (hEdge : GuestEdgeGuard D e)

def chosenGuest (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) :=
  catalogueChoiceAt D e m B hθ hLabel hEdge r
    (fun s _ => certifiedGuestBags D e m B hθ hLabel hEdge s) x hx hrb

theorem certifiedGuest_choice (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) :
    (certifiedGuestBags D e m B hθ hLabel hEdge r x hx hrb).val =
      (chosenGuest D e m B hθ hLabel hEdge r x hx hrb).bag := by
  rw [certifiedGuestBags_eq]
  rfl

theorem certifiedGuest_contains (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) :
    exactRequestedTokens D e r
      (previousBags D e m B r (fun s _ => certifiedGuestBags D e m B hθ hLabel hEdge s))
      (rankComponent D e r x) (fun z hz => hrb.trans_le (rankComponent_entry D e r x hx z hz).symm.le) ⊆
      (certifiedGuestBags D e m B hθ hLabel hEdge r x hx hrb).val.val := by
  rw [certifiedGuest_choice]
  exact (chosenGuest D e m B hθ hLabel hEdge r x hx hrb).contained

theorem certifiedGuest_bottom_choice (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) (hr : r.value = θ) :
    (certifiedGuestBags D e m B hθ hLabel hEdge r x hx hrb).val.val =
      exactRequestedTokens D e r
        (previousBags D e m B r (fun s _ => certifiedGuestBags D e m B hθ hLabel hEdge s))
        (rankComponent D e r x) (fun z hz => hrb.trans_le (rankComponent_entry D e r x hx z hz).symm.le) := by
  rw [certifiedGuest_choice]
  exact congrArg Subtype.val ((chosenGuest D e m B hθ hLabel hEdge r x hx hrb).bottom hr)

theorem certifiedGuest_common {x y : V} (hxy : G.Adj x y) :
    D.CommonBags (certifiedGuestRaw D e m B hθ hLabel hEdge x)
      (certifiedGuestRaw D e m B hθ hLabel hEdge y) := by
  intro he r hx hxb hy hyb
  change (certifiedGuestBags D e m B hθ hLabel hEdge r x hx hxb).val =
    (certifiedGuestBags D e m B hθ hLabel hEdge r y hy hyb).val
  have hxyChoice : (chosenGuest D e m B hθ hLabel hEdge r x hx hxb).bag =
      (chosenGuest D e m B hθ hLabel hEdge r y hy hyb).bag := by
    unfold chosenGuest catalogueChoiceAt
    apply chooseBag_congr D m B (Subtype.ext he)
    apply Subtype.ext
    exact exactRequestedTokens_congr D e r _ (rankComponent_adj_eq D e r hxy he hx hy)
      (fun z hz => hxb.trans_le (rankComponent_entry D e r x hx z hz).symm.le)
      (fun z hz => hyb.trans_le (rankComponent_entry D e r y hy z hz).symm.le)
  exact (certifiedGuest_choice D e m B hθ hLabel hEdge r x hx hxb).trans
    (hxyChoice.trans (certifiedGuest_choice D e m B hθ hLabel hEdge r y hy hyb).symm)

theorem certifiedGuest_own {x y : V} (hxy : G.Adj x y) :
    D.OwnBagWitness (certifiedGuestRaw D e m B hθ hLabel hEdge x)
      (certifiedGuestRaw D e m B hθ hLabel hEdge y) := by
  intro hx
  let r := D.startSlot hx
  have hxr : D.g (e x) ≤ r.value := (D.startSlot_value hx).ge
  have hrb : r.value < D.entry (e x) := (D.startSlot_value hx).symm ▸ hx
  refine ⟨?_,?_⟩
  · change D.nameToken r (e y) ∈ (certifiedGuestBags D e m B hθ hLabel hEdge r x hxr hrb).val.val
    apply certifiedGuest_contains D e m B hθ hLabel hEdge r x hxr hrb
    exact Or.inl ⟨y,Or.inr (Set.mem_iUnion.mpr ⟨⟨x,rankComponent_root D e r x⟩,hxy⟩),rfl⟩
  · intro he hs
    change requestPrefix D e r
      (previousBags D e m B r (fun s _ => certifiedGuestBags D e m B hθ hLabel hEdge s))
      y hs (hrb.trans_le he.symm.le) ∈ (certifiedGuestBags D e m B hθ hLabel hEdge r x hxr hrb).val.val
    apply certifiedGuest_contains D e m B hθ hLabel hEdge r x hxr hrb
    exact Or.inr ⟨⟨y,rankComponent_adj_mem D e r hxy he hxr hs.le,hs⟩,rfl⟩

theorem certifiedGuest_bottom (x : V) :
    D.BottomValid (certifiedGuestRaw D e m B hθ hLabel hEdge x) := by
  intro hx
  have hSub : D.bottomNeighbours (certifiedGuestRaw D e m B hθ hLabel hEdge x) hx ⊆
      e '' G.neighborSet x := by
    intro z hz
    obtain ⟨hAdj,hMem⟩ := hz
    let r := D.startSlot (D.low_listed hx)
    have hxr : D.g (e x) ≤ r.value := (D.startSlot_value (D.low_listed hx)).ge
    have hrb : r.value < D.entry (e x) :=
      (D.startSlot_value (D.low_listed hx)).symm ▸ D.low_listed hx
    have hr : r.value = θ := (D.startSlot_value (D.low_listed hx)).trans (max_eq_left hx.le)
    change D.nameToken r z ∈ (certifiedGuestBags D e m B hθ hLabel hEdge r x hxr hrb).val.val at hMem
    rw [certifiedGuest_bottom_choice D e m B hθ hLabel hEdge r x hxr hrb hr] at hMem
    rcases hMem with ⟨y,_,hy⟩ | ⟨y,_⟩
    · have hez : e y = z := D.nameToken_injective _ hy
      exact ⟨y,e.map_adj_iff.mp (hez.symm ▸ hAdj),hez⟩
    · exact (not_lt_of_ge (hr.le.trans (le_max_left θ (D.label (e y.val)))) y.property.2).elim
  exact ((Cardinal.mk_subtype_le_of_subset hSub).trans Cardinal.mk_image_le).trans_eq (hLabel x).symm

theorem certifiedGuest_order {x y : V} (hxy : G.Adj x y) :
    D.CrossCap (certifiedGuestRaw D e m B hθ hLabel hEdge x)
      (certifiedGuestRaw D e m B hθ hLabel hEdge y) :=
  ⟨fun h => hEdge hxy h,fun h => hEdge (G.symm.symm _ _ hxy) h⟩

/-- Actual compatible profiles in the counted rank bank, not merely an
existence of unrestricted exact descriptions. -/
def certifiedGuestProfiles (keep : Set D.RawCopies)
    (hkeep : ∀ x, certifiedGuestRaw D e m B hθ hLabel hEdge x ∈ keep) :
    D.GuestProfiles keep e where
  profile x := (certifiedGuestRaw D e m B hθ hLabel hEdge x).2
  kept := hkeep
  bottom := certifiedGuest_bottom D e m B hθ hLabel hEdge
  order := certifiedGuest_order D e m B hθ hLabel hEdge
  common := certifiedGuest_common D e m B hθ hLabel hEdge
  own := certifiedGuest_own D e m B hθ hLabel hEdge

end
#print axioms certifiedGuestProfiles
end IU.ValencyUpper

