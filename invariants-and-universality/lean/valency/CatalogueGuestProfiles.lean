module

public import AdmissibleEntryCatalogue

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N V : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) {G : SimpleGraph V} (e : G ↪g D.graph)

abbrev OccupiedEntries := Set.range D.entry

def occupiedEntry (x : N) : OccupiedEntries D := ⟨D.entry x,⟨x,rfl⟩⟩

variable (m : Cardinal.{u} → Cardinal.{u})

abbrev EntryBanks :=
  ∀ b : OccupiedEntries D, EntryCatalogue D b.val (m b.val)

def bankOf (B : EntryBanks D m) (x : N) (r : DegreeCode κ) : Set (SmallSubset (D.Token r) r.value) :=
  ((B (occupiedEntry D x)).atRank r).bank

theorem bankOf_congr (B : EntryBanks D m) {x y : N} (h : D.entry x = D.entry y)
    (r : DegreeCode κ) : bankOf D m B x r = bankOf D m B y r :=
  congrArg (fun b : OccupiedEntries D => ((B b).atRank r).bank) (Subtype.ext h)

def BucketLegal (B : EntryBanks D m) (b : OccupiedEntries D) (r : DegreeCode κ) : Set (D.Token r) :=
  LegalToken D b.val r (fun s _ => ((B b).atRank s).bank)

structure ChosenBag (B : EntryBanks D m) (b : OccupiedEntries D) (r : DegreeCode κ)
    (asked : SmallSubset (D.Token r) r.value) where
  bag : SmallSubset (D.Token r) r.value
  contained : asked.val ⊆ bag.val
  inBank : bag ∈ ((B b).atRank r).bank
  bottom : r.value = θ → bag = asked

/-- At bottom keep the exact component bag, and at every higher rank
choose one cofinal cover. Equal component requests get the same choice. -/
def chooseBag (B : EntryBanks D m) (b : OccupiedEntries D) (r : DegreeCode κ)
    (hr : θ ≤ r.value) (hrb : r.value < b.val)
    (asked : SmallSubset (D.Token r) r.value) (hLegal : asked.val ⊆ BucketLegal D m B b r) :
    ChosenBag D m B b r asked := by
  classical
  have hf := (B b).cover r hr hrb asked hLegal
  exact if h : r.value = θ then
    ⟨asked,Set.Subset.rfl,(B b).exact_bottom r h (hr.trans_lt hrb) asked hLegal,fun _ => rfl⟩
    else ⟨hf.choose,hf.choose_spec.2,hf.choose_spec.1,fun he => (h he).elim⟩

theorem chooseBag_congr (B : EntryBanks D m)
    {b c : OccupiedEntries D} (he : b = c) (r : DegreeCode κ) (hr : θ ≤ r.value)
    (hrb : r.value < b.val) (hrc : r.value < c.val)
    (s t : SmallSubset (D.Token r) r.value) (hs : s.val ⊆ BucketLegal D m B b r)
    (ht : t.val ⊆ BucketLegal D m B c r) (hst : s = t) :
    (chooseBag D m B b r hr hrb s hs).bag = (chooseBag D m B c r hr hrc t ht).bag := by
  subst c
  subst t
  rfl

/-- The earlier-endpoint edge guard, inherited from the actual readback
name graph. This is only used to show that a demanded neighbor name is
through the entry of the component. -/
def GuestEdgeGuard : Prop :=
  ∀ {x y}, G.Adj x y → D.entry (e x) < D.entry (e y) → D.entry (e y) ≤ D.label (e x)

variable (B : EntryBanks D m)

def CertifiedGuestAt (r : DegreeCode κ) : Type u :=
  ∀ x : V, D.g (e x) ≤ r.value → r.value < D.entry (e x) →
    {s : SmallSubset (D.Token r) r.value // s ∈ bankOf D m B (e x) r}

def previousBags (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → CertifiedGuestAt D e m B s) :
    ∀ s : DegreeCode κ, s.value < r.value → GuestBagsAt D e s :=
  fun s hs x hx hE => (low s hs x hx hE).val

theorem componentTokens_legal (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → CertifiedGuestAt D e m B s)
    (hEdge : GuestEdgeGuard D e) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x))
    (hC : ∀ z ∈ rankComponent D e r x, r.value < D.entry (e z)) :
    exactRequestedTokens D e r (previousBags D e m B r low) (rankComponent D e r x) hC ⊆
      BucketLegal D m B (occupiedEntry D (e x)) r := by
  intro t ht
  rcases ht with ⟨y,hy,rfl⟩ | ⟨z,rfl⟩
  · apply (nameToken_legal D _ _ _ _).mpr
    change D.entry (e y) ≤ D.entry (e x)
    rcases hy with hy | hy
    · exact (rankComponent_entry D e r x hx y hy).le
    · obtain ⟨z,hzy⟩ := Set.mem_iUnion.mp hy
      have he := rankComponent_entry D e r x hx z.val z.property
      have hz := (guestComponent_eligible D e ⟨rfl,hx⟩ z.property).2
      by_contra! h
      have h' := he.trans_lt h
      have hLabel := hEdge hzy h'
      exact ((hrb.trans h).not_ge (hLabel.trans ((le_max_right _ _).trans hz)))
  · apply requestPrefix_legal D e _ r _ (previousBags D e m B r low) z.val z.property.2
      (hC z.val z.property.1) (rankComponent_entry D e r x hx z.val z.property.1)
    intro s
    have hMem := (low s.val s.property.2 z.val s.property.1
      (s.property.2.trans (hC z.val z.property.1))).property
    change (low s.val s.property.2 z.val s.property.1
      (s.property.2.trans (hC z.val z.property.1))).val ∈ bankOf D m B (e x) s.val
    rw [← bankOf_congr D m B (rankComponent_entry D e r x hx z.val z.property.1)]
    exact hMem

def catalogueChoiceAt (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → CertifiedGuestAt D e m B s)
    (x : V) (hx : D.g (e x) ≤ r.value) (hrb : r.value < D.entry (e x)) :
    ChosenBag D m B (occupiedEntry D (e x)) r
      (guestBagsStep D e hθ hLabel r (previousBags D e m B r low) x hx hrb) :=
  chooseBag D m B (occupiedEntry D (e x)) r ((le_max_left _ _).trans hx) hrb _
    (componentTokens_legal D e m B r low hEdge x hx hrb
      (fun z hz => hrb.trans_le (rankComponent_entry D e r x hx z hz).symm.le))

def certifiedGuestStep (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → CertifiedGuestAt D e m B s) :
    CertifiedGuestAt D e m B r :=
  fun x hx hrb =>
    let c := catalogueChoiceAt D e m B hθ hLabel hEdge r low x hx hrb
    ⟨c.bag,c.inBank⟩

/-- The actual guest realization in the admissible catalogs, built by
well-founded recursion and choosing only covers of admissible requests. -/
def certifiedGuestBags (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (r : DegreeCode κ) : CertifiedGuestAt D e m B r :=
  LabeledNameGraph.tokenWF.fix (certifiedGuestStep D e m B hθ hLabel hEdge) r

theorem certifiedGuestBags_eq (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (r : DegreeCode κ) :
    certifiedGuestBags D e m B hθ hLabel hEdge r =
      certifiedGuestStep D e m B hθ hLabel hEdge r
        (fun s _ => certifiedGuestBags D e m B hθ hLabel hEdge s) :=
  WellFounded.fix_eq _ _ _

def certifiedGuestRaw (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (x : V) : D.RawCopies :=
  ⟨e x,fun s h hs => (certifiedGuestBags D e m B hθ hLabel hEdge s x h hs).val⟩

theorem certifiedGuestRaw_inBank (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (x : V) (r : DegreeCode κ) (hx : D.g (e x) ≤ r.value)
    (hr : r.value < D.entry (e x)) :
    (certifiedGuestRaw D e m B hθ hLabel hEdge x).2 r hx hr ∈ bankOf D m B (e x) r :=
  (certifiedGuestBags D e m B hθ hLabel hEdge r x hx hr).property

end
#print axioms certifiedGuestBags
end IU.ValencyUpper

