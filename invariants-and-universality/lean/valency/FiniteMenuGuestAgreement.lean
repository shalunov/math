module

public import FiniteMenuGuestSelection

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N V : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) {G : SimpleGraph V} (e : G ↪g D.graph)
variable (B : FiniteBanks D)
variable (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y) (hEdge : GuestEdgeGuard D e) (hFit : GuestBottomFits D e B hθ hLabel hEdge)

def chosenFiniteGuest (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) :=
  menuCatalogueChoiceAt D e B hθ hLabel hEdge hFit r
    (fun s _ => menuGuestBags D e B hθ hLabel hEdge hFit s) x hx hrb

theorem menuGuest_choice (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) :
    (menuGuestBags D e B hθ hLabel hEdge hFit r x hx hrb).val =
      (chosenFiniteGuest D e B hθ hLabel hEdge hFit r x hx hrb).bag := by
  rw [menuGuestBags_eq]
  rfl

theorem menuGuest_contains (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) :
    exactRequestedTokens D e r
      (menuPreviousBags D e B r (fun s _ => menuGuestBags D e B hθ hLabel hEdge hFit s))
      (rankComponent D e r x) (fun z hz => hrb.trans_le (rankComponent_entry D e r x hx z hz).symm.le) ⊆
      (menuGuestBags D e B hθ hLabel hEdge hFit r x hx hrb).val.val := by
  rw [menuGuest_choice]
  exact (chosenFiniteGuest D e B hθ hLabel hEdge hFit r x hx hrb).contained

theorem menuGuest_bottom_choice (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x)) (hr : r.value = θ) :
    (menuGuestBags D e B hθ hLabel hEdge hFit r x hx hrb).val.val =
      exactRequestedTokens D e r
        (menuPreviousBags D e B r (fun s _ => menuGuestBags D e B hθ hLabel hEdge hFit s))
        (rankComponent D e r x) (fun z hz => hrb.trans_le (rankComponent_entry D e r x hx z hz).symm.le) := by
  rw [menuGuest_choice]
  exact congrArg Subtype.val ((chosenFiniteGuest D e B hθ hLabel hEdge hFit r x hx hrb).bottom hr)

theorem menuGuest_common {x y : V} (hxy : G.Adj x y) :
    D.CommonBags (menuGuestRaw D e B hθ hLabel hEdge hFit x)
      (menuGuestRaw D e B hθ hLabel hEdge hFit y) := by
  intro he r hx hxb hy hyb
  change (menuGuestBags D e B hθ hLabel hEdge hFit r x hx hxb).val =
    (menuGuestBags D e B hθ hLabel hEdge hFit r y hy hyb).val
  have hxyChoice : (chosenFiniteGuest D e B hθ hLabel hEdge hFit r x hx hxb).bag =
      (chosenFiniteGuest D e B hθ hLabel hEdge hFit r y hy hyb).bag := by
    unfold chosenFiniteGuest menuCatalogueChoiceAt
    apply chooseFiniteBag_congr D B (Subtype.ext he)
    apply Subtype.ext
    exact exactRequestedTokens_congr D e r _ (rankComponent_adj_eq D e r hxy he hx hy)
      (fun z hz => hxb.trans_le (rankComponent_entry D e r x hx z hz).symm.le)
      (fun z hz => hyb.trans_le (rankComponent_entry D e r y hy z hz).symm.le)
  exact (menuGuest_choice D e B hθ hLabel hEdge hFit r x hx hxb).trans
    (hxyChoice.trans (menuGuest_choice D e B hθ hLabel hEdge hFit r y hy hyb).symm)

theorem menuGuest_own {x y : V} (hxy : G.Adj x y) :
    D.OwnBagWitness (menuGuestRaw D e B hθ hLabel hEdge hFit x)
      (menuGuestRaw D e B hθ hLabel hEdge hFit y) := by
  intro hx
  let r := D.startSlot hx
  have hxr : D.g (e x) ≤ r.value := (D.startSlot_value hx).ge
  have hrb : r.value < D.entry (e x) := (D.startSlot_value hx).symm ▸ hx
  refine ⟨?_,?_⟩
  · change D.nameToken r (e y) ∈ (menuGuestBags D e B hθ hLabel hEdge hFit r x hxr hrb).val.val
    apply menuGuest_contains D e B hθ hLabel hEdge hFit r x hxr hrb
    exact Or.inl ⟨y,Or.inr (Set.mem_iUnion.mpr ⟨⟨x,rankComponent_root D e r x⟩,hxy⟩),rfl⟩
  · intro he hs
    change requestPrefix D e r
      (menuPreviousBags D e B r (fun s _ => menuGuestBags D e B hθ hLabel hEdge hFit s))
      y hs (hrb.trans_le he.symm.le) ∈ (menuGuestBags D e B hθ hLabel hEdge hFit r x hxr hrb).val.val
    apply menuGuest_contains D e B hθ hLabel hEdge hFit r x hxr hrb
    exact Or.inr ⟨⟨y,rankComponent_adj_mem D e r hxy he hxr hs.le,hs⟩,rfl⟩

theorem menuGuest_bottom (x : V) :
    D.BottomValid (menuGuestRaw D e B hθ hLabel hEdge hFit x) := by
  intro hx
  have hSub : D.bottomNeighbours (menuGuestRaw D e B hθ hLabel hEdge hFit x) hx ⊆
      e '' G.neighborSet x := by
    intro z hz
    obtain ⟨hAdj,hMem⟩ := hz
    let r := D.startSlot (D.low_listed hx)
    have hxr : D.g (e x) ≤ r.value := (D.startSlot_value (D.low_listed hx)).ge
    have hrb : r.value < D.entry (e x) :=
      (D.startSlot_value (D.low_listed hx)).symm ▸ D.low_listed hx
    have hr : r.value = θ := (D.startSlot_value (D.low_listed hx)).trans (max_eq_left hx.le)
    change D.nameToken r z ∈ (menuGuestBags D e B hθ hLabel hEdge hFit r x hxr hrb).val.val at hMem
    rw [menuGuest_bottom_choice D e B hθ hLabel hEdge hFit r x hxr hrb hr] at hMem
    rcases hMem with ⟨y,_,hy⟩ | ⟨y,_⟩
    · have hez : e y = z := D.nameToken_injective _ hy
      exact ⟨y,e.map_adj_iff.mp (hez.symm ▸ hAdj),hez⟩
    · exact (not_lt_of_ge (hr.le.trans (le_max_left θ (D.label (e y.val)))) y.property.2).elim
  exact ((Cardinal.mk_subtype_le_of_subset hSub).trans Cardinal.mk_image_le).trans_eq (hLabel x).symm

theorem menuGuest_order {x y : V} (hxy : G.Adj x y) :
    D.CrossCap (menuGuestRaw D e B hθ hLabel hEdge hFit x)
      (menuGuestRaw D e B hθ hLabel hEdge hFit y) :=
  ⟨fun h => hEdge hxy h,fun h => hEdge (G.symm.symm _ _ hxy) h⟩

/-- Actual compatible profiles in the counted rank bank, not merely an
existence of unrestricted exact descriptions. -/
def menuGuestProfiles (keep : Set D.RawCopies)
    (hkeep : ∀ x, menuGuestRaw D e B hθ hLabel hEdge hFit x ∈ keep) :
    D.GuestProfiles keep e where
  profile x := (menuGuestRaw D e B hθ hLabel hEdge hFit x).2
  kept := hkeep
  bottom := menuGuest_bottom D e B hθ hLabel hEdge hFit
  order := menuGuest_order D e B hθ hLabel hEdge hFit
  common := menuGuest_common D e B hθ hLabel hEdge hFit
  own := menuGuest_own D e B hθ hLabel hEdge hFit

end
#print axioms menuGuestProfiles
end IU.ValencyUpper

