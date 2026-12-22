module

public import FiniteLadderComplexCatalogues

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N V : Type u} {κ θ : Cardinal.{u}} (D : LabeledNameGraph N κ θ)
variable {G : SimpleGraph V} (e : G ↪g D.graph)

def bottomPast (s : DegreeCode κ) (hs : s.value < (bottomRank D).value) : GuestBagsAt D e s :=
  fun x hx _ => False.elim ((hs.trans_eq (bottomRank_value D)).not_ge
    ((le_max_left θ (D.label (e x))).trans hx))

theorem bottom_requested_past_irrelevant (C : Set V)
    (hC : ∀ z ∈ C, (bottomRank D).value < D.entry (e z))
    (past : ∀ s : DegreeCode κ, s.value < (bottomRank D).value → GuestBagsAt D e s) :
    exactRequestedTokens D e (bottomRank D) past C hC =
      (fun x => D.nameToken (bottomRank D) (e x)) '' (C ∪ boundary (G := G) C) := by
  ext t
  constructor
  · rintro (h | ⟨z,_⟩)
    · exact h
    · exact ((z.property.2.trans_eq (bottomRank_value D)).not_ge (le_max_left _ _)).elim
  · exact Or.inl

theorem bottom_requested_legal (hEdge : GuestEdgeGuard D e) (x : V)
    (hx : D.g (e x) ≤ (bottomRank D).value) :
    (fun x => D.nameToken (bottomRank D) (e x)) '' (rankComponent D e (bottomRank D) x ∪
      boundary (G := G) (rankComponent D e (bottomRank D) x)) ⊆ bottomTokenPool D (D.entry (e x)) := by
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨e y,?_,rfl⟩
  change D.entry (e y) ≤ D.entry (e x)
  rcases hy with hy | hy
  · exact (rankComponent_entry D e (bottomRank D) x hx y hy).le
  · obtain ⟨z,hzy⟩ := Set.mem_iUnion.mp hy
    have he := rankComponent_entry D e (bottomRank D) x hx z.val z.property
    have hz := (guestComponent_eligible D e ⟨rfl,hx⟩ z.property).2
    by_contra! h
    have hL := hEdge hzy (he.trans_lt h)
    have hθb := D.theta_lt_entry (e x)
    have hrb : (bottomRank D).value < D.entry (e x) := (bottomRank_value D).symm ▸ hθb
    exact ((hrb.trans h).not_ge (hL.trans ((le_max_right _ _).trans hz)))

/-- The collection to be submitted to the E-cover is genuinely the exact
θ-bag requests, computed before any higher catalog or choice is known. -/
def actualBottomRequest (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) :
    ExactBottomPool D (D.entry (e x)) := by
  let r := bottomRank D
  have hr : r.value < D.entry (e x) := (bottomRank_value D).symm ▸ D.theta_lt_entry (e x)
  let s := guestBagsStep D e hθ hLabel r (bottomPast D e) x hx hr
  have hs : s.val ⊆ bottomTokenPool D (D.entry (e x)) := by
    change exactRequestedTokens D e r (bottomPast D e) (rankComponent D e r x)
      (fun z hz => hr.trans_le (rankComponent_entry D e r x hx z hz).symm.le) ⊆ _
    rw [bottom_requested_past_irrelevant]
    exact bottom_requested_legal D e hEdge x hx
  exact ⟨s,hs⟩

theorem actualBottomRequest_eq_any_past
    (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y)
    (hEdge : GuestEdgeGuard D e) (x : V) (hx : D.g (e x) ≤ (bottomRank D).value)
    (hr : (bottomRank D).value < D.entry (e x))
    (past : ∀ s : DegreeCode κ, s.value < (bottomRank D).value → GuestBagsAt D e s) :
    guestBagsStep D e hθ hLabel (bottomRank D) past x hx hr =
      (actualBottomRequest D e hθ hLabel hEdge x hx).val := by
  apply Subtype.ext
  let r := bottomRank D
  change exactRequestedTokens D e r past (rankComponent D e r x)
      (fun z hz => hr.trans_le (rankComponent_entry D e r x hx z hz).symm.le) =
    exactRequestedTokens D e r (bottomPast D e) (rankComponent D e r x)
      (fun z hz => hr.trans_le (rankComponent_entry D e r x hx z hz).symm.le)
  rw [bottom_requested_past_irrelevant,bottom_requested_past_irrelevant]

structure FiniteBanks where
  menu : ∀ b : OccupiedEntries D, BottomChoice D b.val
  atEntry : ∀ b : OccupiedEntries D, FiniteEntryCatalogue D b.val (menu b)

def finiteBankOf (B : FiniteBanks D) (x : N) (r : DegreeCode κ) : Set (SmallSubset (D.Token r) r.value) :=
  ((B.atEntry (occupiedEntry D x)).atRank r).bank

theorem finiteBankOf_congr (B : FiniteBanks D) {x y : N} (h : D.entry x = D.entry y)
    (r : DegreeCode κ) : finiteBankOf D B x r = finiteBankOf D B y r :=
  congrArg (fun b : OccupiedEntries D => ((B.atEntry b).atRank r).bank) (Subtype.ext h)

def FiniteBucketLegal (B : FiniteBanks D) (b : OccupiedEntries D) (r : DegreeCode κ) : Set (D.Token r) :=
  LegalToken D b.val r (fun s _ => ((B.atEntry b).atRank s).bank)

def GuestBottomFits (B : FiniteBanks D)
    (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y) (hEdge : GuestEdgeGuard D e) : Prop :=
  ∀ x hx, (actualBottomRequest D e hθ hLabel hEdge x hx) ∈ (B.menu (occupiedEntry D (e x))).val

structure FiniteChosenBag (B : FiniteBanks D) (b : OccupiedEntries D) (r : DegreeCode κ)
    (asked : SmallSubset (D.Token r) r.value) where
  bag : SmallSubset (D.Token r) r.value
  contained : asked.val ⊆ bag.val
  inBank : bag ∈ ((B.atEntry b).atRank r).bank
  bottom : r.value = θ → bag = asked

def chooseFiniteBag (B : FiniteBanks D) (b : OccupiedEntries D) (r : DegreeCode κ)
    (hr : θ ≤ r.value) (asked : SmallSubset (D.Token r) r.value)
    (hLegal : asked.val ⊆ FiniteBucketLegal D B b r)
    (hBottom : r.value = θ → asked ∈ ((B.atEntry b).atRank r).bank) :
    FiniteChosenBag D B b r asked := by
  classical
  exact if h : r.value = θ then
    ⟨asked,Set.Subset.rfl,hBottom h,fun _ => rfl⟩
  else
    let c := (B.atEntry b).cover_above r (hr.lt_of_ne (Ne.symm h)) asked hLegal
    ⟨c.choose,c.choose_spec.2,c.choose_spec.1,fun he => (h he).elim⟩

theorem chooseFiniteBag_congr (B : FiniteBanks D) {b c : OccupiedEntries D} (he : b = c)
    (r : DegreeCode κ) (hr : θ ≤ r.value)
    (s t : SmallSubset (D.Token r) r.value)
    (hs : s.val ⊆ FiniteBucketLegal D B b r) (ht : t.val ⊆ FiniteBucketLegal D B c r)
    (hs' : r.value = θ → s ∈ ((B.atEntry b).atRank r).bank)
    (ht' : r.value = θ → t ∈ ((B.atEntry c).atRank r).bank) (hst : s = t) :
    (chooseFiniteBag D B b r hr s hs hs').bag = (chooseFiniteBag D B c r hr t ht ht').bag := by
  subst c
  subst t
  rfl

end

#print axioms actualBottomRequest_eq_any_past
#print axioms chooseFiniteBag
end IU.ValencyUpper

