module

public import GuestBoundedComponents

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N V : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) {G : SimpleGraph V} (e : G ↪g D.graph)

def GuestBagsAt (r : DegreeCode κ) : Type u :=
  ∀ x : V, D.g (e x) ≤ r.value → r.value < D.entry (e x) →
    SmallSubset (D.Token r) r.value

/-- A real proper-prefix token for a guest point, assembled only from
the earlier ranks. -/
def requestPrefix (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → GuestBagsAt D e s)
    (z : V) (hz : D.g (e z) < r.value) (hEntry : r.value < D.entry (e z)) : D.Token r :=
  (D.tokenEquiv r).symm (Sum.inr ⟨⟨e z,hz⟩,
    fun s => low s.val s.property.2 z s.property.1 (s.property.2.trans hEntry)⟩)

def exactRequestedTokens (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → GuestBagsAt D e s)
    (C : Set V) (hC : ∀ x ∈ C, r.value < D.entry (e x)) : Set (D.Token r) :=
  (fun x => D.nameToken r (e x)) '' (C ∪ boundary (G := G) C) ∪
    Set.range (fun z : {x : V // x ∈ C ∧ D.g (e x) < r.value} =>
      requestPrefix D e r low z.val z.property.2 (hC z.val z.property.1))

theorem exactRequestedTokens_congr (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → GuestBagsAt D e s)
    {C B : Set V} (h : C = B) (hC : ∀ x ∈ C, r.value < D.entry (e x))
    (hB : ∀ x ∈ B, r.value < D.entry (e x)) :
    exactRequestedTokens D e r low C hC = exactRequestedTokens D e r low B hB := by
  subst B
  rfl

theorem exactRequestedTokens_card (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → GuestBagsAt D e s)
    (C : Set V) (hC : ∀ x ∈ C, r.value < D.entry (e x)) (hr : ℵ₀ ≤ r.value)
    (h : Cardinal.mk ↥(C ∪ boundary (G := G) C) ≤ r.value) :
    Cardinal.mk (exactRequestedTokens D e r low C hC) ≤ r.value := by
  have hR : Cardinal.mk ↥(Set.range (fun z : {x : V // x ∈ C ∧ D.g (e x) < r.value} =>
      requestPrefix D e r low z.val z.property.2 (hC z.val z.property.1))) ≤ r.value := by
    exact Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le_of_subset
      (p := fun x => x ∈ C ∧ D.g (e x) < r.value)
      (q := fun x => x ∈ C ∪ boundary (G := G) C) fun _ hz => Or.inl hz.1).trans h)
  exact (Cardinal.mk_union_le _ _).trans
    ((add_le_add (Cardinal.mk_image_le.trans h) hR).trans_eq (Cardinal.add_eq_self hr))

def rankComponent (r : DegreeCode κ) (x : V) : Set V :=
  guestComponent D e (D.entry (e x)) r.value x

theorem rankComponent_root (r : DegreeCode κ) (x : V) :
    x ∈ rankComponent D e r x := SimpleGraph.Reachable.rfl

theorem rankComponent_entry (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value)
    (z : V) (hz : z ∈ rankComponent D e r x) : D.entry (e z) = D.entry (e x) :=
  (guestComponent_eligible D e ⟨rfl,hx⟩ hz).1

theorem rankComponent_adj_eq (r : DegreeCode κ) {x y : V}
    (hxy : G.Adj x y) (he : D.entry (e x) = D.entry (e y))
    (hx : D.g (e x) ≤ r.value) (hy : D.g (e y) ≤ r.value) :
    rankComponent D e r x = rankComponent D e r y := by
  change guestComponent D e (D.entry (e x)) r.value x =
    guestComponent D e (D.entry (e y)) r.value y
  rw [← he]
  exact guestComponent_equal_of_adj D e hxy ⟨rfl,hx⟩ ⟨he.symm,hy⟩

theorem rankComponent_adj_mem (r : DegreeCode κ) {x y : V}
    (hxy : G.Adj x y) (he : D.entry (e y) = D.entry (e x))
    (hx : D.g (e x) ≤ r.value) (hy : D.g (e y) ≤ r.value) :
    y ∈ rankComponent D e r x :=
  SimpleGraph.Adj.reachable ⟨hxy,⟨rfl,hx⟩,⟨he,hy⟩⟩

def guestBagsStep (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (r : DegreeCode κ) (low : ∀ s : DegreeCode κ, s.value < r.value → GuestBagsAt D e s) :
    GuestBagsAt D e r :=
  fun x hx hEntry =>
    let hC (z : V) (hz : z ∈ rankComponent D e r x) : r.value < D.entry (e z) :=
      hEntry.trans_le (rankComponent_entry D e r x hx z hz).symm.le
    have hr : ℵ₀ ≤ r.value := (hθ.trans (le_max_left _ _)).trans hx
    ⟨exactRequestedTokens D e r low (rankComponent D e r x) hC,
      exactRequestedTokens_card D e r low (rankComponent D e r x) hC hr
        (guestComponent_boundary_card D e hr hLabel ⟨rfl,hx⟩)⟩

/-- Every guest gets the literal shared component description by
well-founded recursion. At this stage use the exact requested set at
every rank; no bounded-size catalog across guests is asserted. -/
def exactGuestBags (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (r : DegreeCode κ) : GuestBagsAt D e r :=
  LabeledNameGraph.tokenWF.fix (guestBagsStep D e hθ hLabel) r

theorem exactGuestBags_eq (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (r : DegreeCode κ) :
    exactGuestBags D e hθ hLabel r =
      guestBagsStep D e hθ hLabel r (fun s _ => exactGuestBags D e hθ hLabel s) :=
  WellFounded.fix_eq _ _ _

def guestRaw (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (x : V) : D.RawCopies :=
  ⟨e x,fun r => exactGuestBags D e hθ hLabel r x⟩

variable (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)

theorem guestRaw_common {x y : V} (hxy : G.Adj x y) :
    D.CommonBags (guestRaw D e hθ hLabel x) (guestRaw D e hθ hLabel y) := by
  intro he r hx hxb hy hyb
  change exactGuestBags D e hθ hLabel r x hx hxb = exactGuestBags D e hθ hLabel r y hy hyb
  rw [exactGuestBags_eq]
  apply Subtype.ext
  let hC (z : V) (hz : z ∈ rankComponent D e r x) : r.value < D.entry (e z) :=
    hxb.trans_le (rankComponent_entry D e r x hx z hz).symm.le
  let hB (z : V) (hz : z ∈ rankComponent D e r y) : r.value < D.entry (e z) :=
    hyb.trans_le (rankComponent_entry D e r y hy z hz).symm.le
  change exactRequestedTokens D e r _ (rankComponent D e r x) hC =
    exactRequestedTokens D e r _ (rankComponent D e r y) hB
  exact exactRequestedTokens_congr D e r _ (rankComponent_adj_eq D e r hxy he hx hy) hC hB

theorem guestRaw_name_first_bag {x y : V} (hxy : G.Adj x y)
    (hx : D.g (e x) < D.entry (e x)) :
    D.nameToken (D.startSlot hx) (e y) ∈ (D.startBag (guestRaw D e hθ hLabel x) hx).val := by
  let r := D.startSlot hx
  have hxr : D.g (e x) ≤ r.value := (D.startSlot_value hx).ge
  have hrb : r.value < D.entry (e x) := by rw [D.startSlot_value]; exact hx
  change D.nameToken r (e y) ∈ (exactGuestBags D e hθ hLabel r x hxr hrb).val
  rw [exactGuestBags_eq]
  exact Or.inl ⟨y,Or.inr (Set.mem_iUnion.mpr ⟨⟨x,rankComponent_root D e r x⟩,hxy⟩),rfl⟩

theorem guestRaw_owns {x y : V} (hxy : G.Adj x y) :
    D.OwnBagWitness (guestRaw D e hθ hLabel x) (guestRaw D e hθ hLabel y) := by
  intro hx
  refine ⟨guestRaw_name_first_bag D e hθ hLabel hxy hx,?_⟩
  intro he hs
  let r := D.startSlot hx
  have hxr : D.g (e x) ≤ r.value := (D.startSlot_value hx).ge
  have hrb : r.value < D.entry (e x) := by rw [D.startSlot_value]; exact hx
  have hyr : y ∈ rankComponent D e r x := rankComponent_adj_mem D e r hxy he hxr hs.le
  change requestPrefix D e r (fun s _ => exactGuestBags D e hθ hLabel s)
    y hs (hrb.trans_le he.symm.le) ∈ (exactGuestBags D e hθ hLabel r x hxr hrb).val
  rw [exactGuestBags_eq]
  exact Or.inr ⟨⟨y,hyr,hs⟩,rfl⟩

theorem guestRaw_bottom (x : V) : D.BottomValid (guestRaw D e hθ hLabel x) := by
  intro hx
  have hSub : D.bottomNeighbours (guestRaw D e hθ hLabel x) hx ⊆ e '' G.neighborSet x := by
    intro z hz
    obtain ⟨hAdj,hMem⟩ := hz
    let r := D.startSlot (D.low_listed hx)
    have hxr : D.g (e x) ≤ r.value := (D.startSlot_value (D.low_listed hx)).ge
    have hrb : r.value < D.entry (e x) := by rw [D.startSlot_value]; exact D.low_listed hx
    change D.nameToken r z ∈ (exactGuestBags D e hθ hLabel r x hxr hrb).val at hMem
    rw [exactGuestBags_eq] at hMem
    let hC (t : V) (ht : t ∈ rankComponent D e r x) : r.value < D.entry (e t) :=
      hrb.trans_le (rankComponent_entry D e r x hxr t ht).symm.le
    change D.nameToken r z ∈ exactRequestedTokens D e r (fun s _ => exactGuestBags D e hθ hLabel s)
      (rankComponent D e r x) hC at hMem
    rcases hMem with ⟨y,_,hy⟩ | ⟨y,hy⟩
    · have hz : e y = z := D.nameToken_injective _ hy
      exact ⟨y,e.map_adj_iff.mp (hz.symm ▸ hAdj),hz⟩
    · have hs := y.property.2
      have hy' : D.prefixToken (guestRaw D e hθ hLabel y.val) r hs
          (hrb.trans_le (rankComponent_entry D e r x hxr y.val y.property.1).symm.le) =
          D.nameToken r z := hy
      exact (D.nameToken_ne_prefixToken _ _ _ _ _ hy'.symm).elim
  exact ((Cardinal.mk_subtype_le_of_subset hSub).trans Cardinal.mk_image_le).trans_eq (hLabel x).symm

/-- Exact component profile realization, with no cardinal-budget claim for
the set of all realized profiles over all guests. If the second bank
contains these profiles for a guest then it embeds induced and exactly
valency-preservingly into the capped copy host. -/
def exactGuestProfiles (keep : Set D.RawCopies)
    (hkeep : ∀ x, guestRaw D e hθ hLabel x ∈ keep)
    (hCross : ∀ {x y}, G.Adj x y → D.CrossCap (guestRaw D e hθ hLabel x) (guestRaw D e hθ hLabel y)) :
    D.GuestProfiles keep e where
  profile x := (guestRaw D e hθ hLabel x).2
  kept := hkeep
  bottom := guestRaw_bottom D e hθ hLabel
  order := hCross
  common := guestRaw_common D e hθ hLabel
  own := guestRaw_owns D e hθ hLabel

end

#print axioms exactGuestBags
#print axioms exactGuestProfiles

end IU.ValencyUpper

