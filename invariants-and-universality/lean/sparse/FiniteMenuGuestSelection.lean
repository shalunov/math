module
public import BottomMenuGuestInputs
@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section
variable {N V : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) {G : SimpleGraph V} (e : G ↪g D.graph)
variable (B : FiniteBanks D)

def MenuCertifiedAt (r : DegreeCode κ) : Type u :=
  ∀ x : V, D.g (e x) ≤ r.value → r.value < D.entry (e x) →
    {s : SmallSubset (D.Token r) r.value // s ∈ finiteBankOf D B (e x) r}

def menuPreviousBags (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → MenuCertifiedAt D e B s) :
    ∀ s : DegreeCode κ, s.value < r.value → GuestBagsAt D e s :=
  fun s hs x hx hE => (low s hs x hx hE).val

theorem menuComponentTokens_legal (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → MenuCertifiedAt D e B s)
    (hEdge : GuestEdgeGuard D e) (x : V) (hx : D.g (e x) ≤ r.value)
    (hrb : r.value < D.entry (e x))
    (hC : ∀ z ∈ rankComponent D e r x, r.value < D.entry (e z)) :
    exactRequestedTokens D e r (menuPreviousBags D e B r low) (rankComponent D e r x) hC ⊆
      FiniteBucketLegal D B (occupiedEntry D (e x)) r := by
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
  · apply requestPrefix_legal D e _ r _ (menuPreviousBags D e B r low) z.val z.property.2
      (hC z.val z.property.1) (rankComponent_entry D e r x hx z.val z.property.1)
    intro s
    have hMem := (low s.val s.property.2 z.val s.property.1
      (s.property.2.trans (hC z.val z.property.1))).property
    change (low s.val s.property.2 z.val s.property.1
      (s.property.2.trans (hC z.val z.property.1))).val ∈ finiteBankOf D B (e x) s.val
    rw [← finiteBankOf_congr D B (rankComponent_entry D e r x hx z.val z.property.1)]
    exact hMem

def menuCatalogueChoiceAt (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hFit : GuestBottomFits D e B hθ hLabel hEdge)
    (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → MenuCertifiedAt D e B s)
    (x : V) (hx : D.g (e x) ≤ r.value) (hrb : r.value < D.entry (e x)) :
    FiniteChosenBag D B (occupiedEntry D (e x)) r
      (guestBagsStep D e hθ hLabel r (menuPreviousBags D e B r low) x hx hrb) := by
  refine chooseFiniteBag D B (occupiedEntry D (e x)) r ((le_max_left _ _).trans hx) _
    (menuComponentTokens_legal D e B r low hEdge x hx hrb
      (fun z hz => hrb.trans_le (rankComponent_entry D e r x hx z hz).symm.le)) ?_
  intro hr
  have he := eq_bottomRank D hr
  subst r
  rw [(B.atEntry (occupiedEntry D (e x))).bottom_bank,
    actualBottomRequest_eq_any_past D e hθ hLabel hEdge x hx hrb]
  exact ⟨_,hFit x hx,rfl⟩

def menuGuestStep (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hFit : GuestBottomFits D e B hθ hLabel hEdge) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → MenuCertifiedAt D e B s) :
    MenuCertifiedAt D e B r :=
  fun x hx hrb =>
    let c := menuCatalogueChoiceAt D e B hθ hLabel hEdge hFit r low x hx hrb
    ⟨c.bag,c.inBank⟩

/-- The actual guest realization in the admissible catalogs, built by
well-founded recursion and choosing only covers of admissible requests. -/
def menuGuestBags (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hFit : GuestBottomFits D e B hθ hLabel hEdge) (r : DegreeCode κ) : MenuCertifiedAt D e B r :=
  LabeledNameGraph.tokenWF.fix (menuGuestStep D e B hθ hLabel hEdge hFit) r

theorem menuGuestBags_eq (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hFit : GuestBottomFits D e B hθ hLabel hEdge) (r : DegreeCode κ) :
    menuGuestBags D e B hθ hLabel hEdge hFit r =
      menuGuestStep D e B hθ hLabel hEdge hFit r
        (fun s _ => menuGuestBags D e B hθ hLabel hEdge hFit s) :=
  WellFounded.fix_eq _ _ _

def menuGuestRaw (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hFit : GuestBottomFits D e B hθ hLabel hEdge) (x : V) : D.RawCopies :=
  ⟨e x,fun s h hs => (menuGuestBags D e B hθ hLabel hEdge hFit s x h hs).val⟩

theorem menuGuestRaw_inBank (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (hFit : GuestBottomFits D e B hθ hLabel hEdge) (x : V) (r : DegreeCode κ) (hx : D.g (e x) ≤ r.value)
    (hr : r.value < D.entry (e x)) :
    (menuGuestRaw D e B hθ hLabel hEdge hFit x).2 r hx hr ∈ finiteBankOf D B (e x) r :=
  (menuGuestBags D e B hθ hLabel hEdge hFit r x hx hr).property

end
#print axioms menuGuestBags
end IU.ValencyUpper

