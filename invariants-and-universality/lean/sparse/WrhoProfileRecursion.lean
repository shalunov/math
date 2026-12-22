module
public import CountedRepairBottomCatalogue

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N V : Type u} {κ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ ℵ₀) {G : SimpleGraph V} (e : G ↪g D.graph)
variable (B : FiniteBanks D)

/-- One admitted bottom bag per genuine component. A repaired bag may
contain additional names; finite original stars remain exact. -/
structure WrhoBottomPlan where
  pick : ∀ x : V, D.g (e x) ≤ (bottomRank D).value →
    SmallSubset (D.Token (bottomRank D)) (bottomRank D).value
  admitted : ∀ x hx, pick x hx ∈ finiteBankOf D B (e x) (bottomRank D)
  common : ∀ x hx y hy, rankComponent D e (bottomRank D) x =
    rankComponent D e (bottomRank D) y → pick x hx = pick y hy
  shell : ∀ x hx y, y ∈ rankComponent D e (bottomRank D) x ∪
    boundary (G := G) (rankComponent D e (bottomRank D) x) →
    D.nameToken (bottomRank D) (e y) ∈ (pick x hx).val
  noFalse : ∀ x hx, valency G x < ℵ₀ → ∀ z, D.graph.Adj (e x) z →
    D.nameToken (bottomRank D) z ∈ (pick x hx).val → z ∈ e '' G.neighborSet x

theorem wrho_bottom_contains (P : WrhoBottomPlan D e B)
    (past : ∀ s : DegreeCode κ, s.value < (bottomRank D).value → GuestBagsAt D e s)
    (x : V) (hx : D.g (e x) ≤ (bottomRank D).value)
    (hC : ∀ z ∈ rankComponent D e (bottomRank D) x, (bottomRank D).value < D.entry (e z)) :
    exactRequestedTokens D e (bottomRank D) past (rankComponent D e (bottomRank D) x) hC
      ⊆ (P.pick x hx).val := by
  rw [bottom_requested_past_irrelevant]
  rintro _ ⟨y,hy,rfl⟩
  exact P.shell x hx y hy

def wrhoHigherChosen (b : OccupiedEntries D) (r : DegreeCode κ) (hn : ℵ₀ < r.value)
    (s : SmallSubset (D.Token r) r.value) (hS : s.val ⊆ FiniteBucketLegal D B b r) :
    {t : SmallSubset (D.Token r) r.value // t ∈ ((B.atEntry b).atRank r).bank ∧ s.val ⊆ t.val} :=
  ⟨(B.atEntry b).cover_above r hn s hS |>.choose,
    (B.atEntry b).cover_above r hn s hS |>.choose_spec⟩

theorem wrhoHigherChosen_congr {b c : OccupiedEntries D} (hbc : b = c)
    (r : DegreeCode κ) (hn : ℵ₀ < r.value)
    (s t : SmallSubset (D.Token r) r.value)
    (hs : s.val ⊆ FiniteBucketLegal D B b r) (ht : t.val ⊆ FiniteBucketLegal D B c r)
    (he : s = t) :
    (wrhoHigherChosen D B b r hn s hs).val = (wrhoHigherChosen D B c r hn t ht).val := by
  subst c
  subst t
  rfl

variable (P : WrhoBottomPlan D e B)
variable (hLabel : ∀ y, D.label (e y) = valency G y) (hEdge : GuestEdgeGuard D e)

def wrhoGuestStep (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → MenuCertifiedAt D e B s) :
    MenuCertifiedAt D e B r := by
  intro x hx hb
  by_cases h : r = bottomRank D
  · subst r
    exact ⟨P.pick x hx, P.admitted x hx⟩
  · have hlt : ℵ₀ < r.value := (le_max_left _ _ |>.trans hx).lt_of_ne
      (fun he => h (eq_bottomRank D he.symm))
    let c := wrhoHigherChosen D B (occupiedEntry D (e x)) r hlt
      (guestBagsStep D e le_rfl hLabel r (menuPreviousBags D e B r low) x hx hb)
      (menuComponentTokens_legal D e B r low hEdge x hx hb
        (fun z hz => hb.trans_le (rankComponent_entry D e r x hx z hz).symm.le))
    exact ⟨c.val,c.property.1⟩

def wrhoGuestBags (r : DegreeCode κ) : MenuCertifiedAt D e B r :=
  LabeledNameGraph.tokenWF.fix (wrhoGuestStep D e B P hLabel hEdge) r

theorem wrhoGuestBags_eq (r : DegreeCode κ) :
    wrhoGuestBags D e B P hLabel hEdge r =
      wrhoGuestStep D e B P hLabel hEdge r
        (fun s _ => wrhoGuestBags D e B P hLabel hEdge s) :=
  WellFounded.fix_eq _ _ _

theorem wrhoGuestBags_bottom (x : V) (hx : D.g (e x) ≤ (bottomRank D).value)
    (hb : (bottomRank D).value < D.entry (e x)) :
    (wrhoGuestBags D e B P hLabel hEdge (bottomRank D) x hx hb).val = P.pick x hx := by
  rw [wrhoGuestBags_eq]
  simp [wrhoGuestStep]

variable (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value) (hb : r.value < D.entry (e x))

def wrhoGuestAsked :=
  guestBagsStep D e le_rfl hLabel r
    (menuPreviousBags D e B r (fun s _ => wrhoGuestBags D e B P hLabel hEdge s)) x hx hb

theorem wrhoGuestAsked_legal : (wrhoGuestAsked D e B P hLabel hEdge r x hx hb).val ⊆
    FiniteBucketLegal D B (occupiedEntry D (e x)) r :=
  menuComponentTokens_legal D e B r _ hEdge x hx hb
    (fun z hz => hb.trans_le (rankComponent_entry D e r x hx z hz).symm.le)

theorem wrhoGuestBags_above (hn : ℵ₀ < r.value) :
    (wrhoGuestBags D e B P hLabel hEdge r x hx hb).val =
      (wrhoHigherChosen D B (occupiedEntry D (e x)) r hn
        (wrhoGuestAsked D e B P hLabel hEdge r x hx hb)
        (wrhoGuestAsked_legal D e B P hLabel hEdge r x hx hb)).val := by
  rw [wrhoGuestBags_eq]
  have hn' : r ≠ bottomRank D := fun he => hn.ne' (congrArg DegreeCode.value he |>.trans (bottomRank_value D))
  simp [wrhoGuestStep,hn',wrhoGuestAsked]

theorem wrhoGuest_contains :
    (wrhoGuestAsked D e B P hLabel hEdge r x hx hb).val ⊆
      (wrhoGuestBags D e B P hLabel hEdge r x hx hb).val.val := by
  by_cases h : r = bottomRank D
  · subst r
    rw [wrhoGuestBags_bottom]
    exact wrho_bottom_contains D e B P _ x hx
      (fun z hz => hb.trans_le (rankComponent_entry D e _ x hx z hz).symm.le)
  · have hn : ℵ₀ < r.value := (le_max_left _ _ |>.trans hx).lt_of_ne
      (fun he => h (eq_bottomRank D he.symm))
    rw [wrhoGuestBags_above D e B P hLabel hEdge r x hx hb hn]
    exact (wrhoHigherChosen D B (occupiedEntry D (e x)) r hn
        (wrhoGuestAsked D e B P hLabel hEdge r x hx hb)
        (wrhoGuestAsked_legal D e B P hLabel hEdge r x hx hb)).property.2

def wrhoGuestRaw (z : V) : D.RawCopies :=
  ⟨e z,fun r h hr => (wrhoGuestBags D e B P hLabel hEdge r z h hr).val⟩

theorem wrhoGuestRaw_mem (z : V) :
    FiniteAdmitted D B (wrhoGuestRaw D e B P hLabel hEdge z) := by
  intro r hr hb
  exact (wrhoGuestBags D e B P hLabel hEdge r z hr hb).property

theorem wrhoGuest_common {x y : V} (hxy : G.Adj x y) :
    D.CommonBags (wrhoGuestRaw D e B P hLabel hEdge x)
      (wrhoGuestRaw D e B P hLabel hEdge y) := by
  intro he r hx hxb hy hyb
  change D.entry (e x) = D.entry (e y) at he
  change D.g (e x) ≤ r.value at hx
  change D.g (e y) ≤ r.value at hy
  change r.value < D.entry (e x) at hxb
  change r.value < D.entry (e y) at hyb
  change (wrhoGuestBags D e B P hLabel hEdge r x hx hxb).val =
    (wrhoGuestBags D e B P hLabel hEdge r y hy hyb).val
  have hC := rankComponent_adj_eq D e r hxy he hx hy
  by_cases h : r = bottomRank D
  · subst r
    exact (wrhoGuestBags_bottom D e B P hLabel hEdge x hx hxb).trans
      ((P.common x hx y hy hC).trans (wrhoGuestBags_bottom D e B P hLabel hEdge y hy hyb).symm)
  · have hn : ℵ₀ < r.value := (le_max_left _ _ |>.trans hx).lt_of_ne
      (fun he => h (eq_bottomRank D he.symm))
    rw [wrhoGuestBags_above D e B P hLabel hEdge r x hx hxb hn,
      wrhoGuestBags_above D e B P hLabel hEdge r y hy hyb hn]
    apply wrhoHigherChosen_congr D B (Subtype.ext he)
    apply Subtype.ext
    exact exactRequestedTokens_congr D e r _ hC
      (fun z hz => hxb.trans_le (rankComponent_entry D e r x hx z hz).symm.le)
      (fun z hz => hyb.trans_le (rankComponent_entry D e r y hy z hz).symm.le)

theorem wrhoGuest_own {x y : V} (hxy : G.Adj x y) :
    D.OwnBagWitness (wrhoGuestRaw D e B P hLabel hEdge x)
      (wrhoGuestRaw D e B P hLabel hEdge y) := by
  intro hx
  let r := D.startSlot hx
  have hxr : D.g (e x) ≤ r.value := (D.startSlot_value hx).ge
  have hrb : r.value < D.entry (e x) := (D.startSlot_value hx).symm ▸ hx
  refine ⟨?_,?_⟩
  · change D.nameToken r (e y) ∈ (wrhoGuestBags D e B P hLabel hEdge r x hxr hrb).val.val
    apply wrhoGuest_contains D e B P hLabel hEdge r x hxr hrb
    exact Or.inl ⟨y,Or.inr (Set.mem_iUnion.mpr ⟨⟨x,rankComponent_root D e r x⟩,hxy⟩),rfl⟩
  · intro he hs
    change requestPrefix D e r
      (menuPreviousBags D e B r (fun s _ => wrhoGuestBags D e B P hLabel hEdge s))
      y hs (hrb.trans_le he.symm.le) ∈ (wrhoGuestBags D e B P hLabel hEdge r x hxr hrb).val.val
    apply wrhoGuest_contains D e B P hLabel hEdge r x hxr hrb
    exact Or.inr ⟨⟨y,rankComponent_adj_mem D e r hxy he hxr hs.le,hs⟩,rfl⟩

theorem wrhoGuest_bottom (x : V) :
    D.BottomValid (wrhoGuestRaw D e B P hLabel hEdge x) := by
  intro hx
  have hSub : D.bottomNeighbours (wrhoGuestRaw D e B P hLabel hEdge x) hx ⊆
      e '' G.neighborSet x := by
    intro z hz
    obtain ⟨hAdj,hMem⟩ := hz
    let r := D.startSlot (D.low_listed hx)
    have hxr : D.g (e x) ≤ r.value := (D.startSlot_value (D.low_listed hx)).ge
    have hrb : r.value < D.entry (e x) :=
      (D.startSlot_value (D.low_listed hx)).symm ▸ D.low_listed hx
    have hr : r.value = ℵ₀ := (D.startSlot_value (D.low_listed hx)).trans (max_eq_left hx.le)
    change D.nameToken r z ∈ (wrhoGuestBags D e B P hLabel hEdge r x hxr hrb).val.val at hMem
    have aux (s : DegreeCode κ) (hxs : D.g (e x) ≤ s.value) (hsb : s.value < D.entry (e x))
        (hs : s = bottomRank D) :
        D.nameToken s z ∈ (wrhoGuestBags D e B P hLabel hEdge s x hxs hsb).val.val →
          z ∈ e '' G.neighborSet x := by
      subst s
      rw [wrhoGuestBags_bottom]
      exact P.noFalse x hxs ((hLabel x).symm ▸ hx) z hAdj
    exact aux r hxr hrb (eq_bottomRank D hr) hMem
  exact ((Cardinal.mk_subtype_le_of_subset hSub).trans Cardinal.mk_image_le).trans_eq (hLabel x).symm

/-- Feed verified ambient valency preservation, not merely matching labels. -/
def wrhoGuestProfiles (keep : Set D.RawCopies)
    (hkeep : ∀ x, wrhoGuestRaw D e B P hLabel hEdge x ∈ keep) : D.GuestProfiles keep e where
  profile x := (wrhoGuestRaw D e B P hLabel hEdge x).2
  kept := hkeep
  bottom := wrhoGuest_bottom D e B P hLabel hEdge
  order := fun hxy => ⟨fun h => hEdge hxy h,fun h => hEdge (G.symm.symm _ _ hxy) h⟩
  common := wrhoGuest_common D e B P hLabel hEdge
  own := wrhoGuest_own D e B P hLabel hEdge

#print axioms wrhoGuestProfiles
end
end IU.ValencyUpper
