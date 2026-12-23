module
public import WrhoUpper
public import SmallCoverTailMinimum
public import DegreeThresholdRemoval

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N V : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) {G : SimpleGraph V} (e : G ↪g D.graph)
variable (B : FiniteBanks D)

/-- One admitted bottom bag per genuine component. A repaired bag may
contain additional names; original stars below the bottom degree remain exact. -/
structure ThresholdBottomPlan where
  pick : ∀ x : V, D.g (e x) ≤ (bottomRank D).value →
    SmallSubset (D.Token (bottomRank D)) (bottomRank D).value
  admitted : ∀ x hx, pick x hx ∈ finiteBankOf D B (e x) (bottomRank D)
  common : ∀ x hx y hy, rankComponent D e (bottomRank D) x =
    rankComponent D e (bottomRank D) y → pick x hx = pick y hy
  shell : ∀ x hx y, y ∈ rankComponent D e (bottomRank D) x ∪
    boundary (G := G) (rankComponent D e (bottomRank D) x) →
    D.nameToken (bottomRank D) (e y) ∈ (pick x hx).val
  noFalse : ∀ x hx, valency G x < θ → ∀ z, D.graph.Adj (e x) z →
    D.nameToken (bottomRank D) z ∈ (pick x hx).val → z ∈ e '' G.neighborSet x

theorem threshold_bottom_contains (P : ThresholdBottomPlan D e B)
    (past : ∀ s : DegreeCode κ, s.value < (bottomRank D).value → GuestBagsAt D e s)
    (x : V) (hx : D.g (e x) ≤ (bottomRank D).value)
    (hC : ∀ z ∈ rankComponent D e (bottomRank D) x, (bottomRank D).value < D.entry (e z)) :
    exactRequestedTokens D e (bottomRank D) past (rankComponent D e (bottomRank D) x) hC
      ⊆ (P.pick x hx).val := by
  rw [bottom_requested_past_irrelevant]
  rintro _ ⟨y,hy,rfl⟩
  exact P.shell x hx y hy

def thresholdHigherChosen (b : OccupiedEntries D) (r : DegreeCode κ) (hn : θ < r.value)
    (s : SmallSubset (D.Token r) r.value) (hS : s.val ⊆ FiniteBucketLegal D B b r) :
    {t : SmallSubset (D.Token r) r.value // t ∈ ((B.atEntry b).atRank r).bank ∧ s.val ⊆ t.val} :=
  ⟨(B.atEntry b).cover_above r hn s hS |>.choose,
    (B.atEntry b).cover_above r hn s hS |>.choose_spec⟩

theorem thresholdHigherChosen_congr {b c : OccupiedEntries D} (hbc : b = c)
    (r : DegreeCode κ) (hn : θ < r.value)
    (s t : SmallSubset (D.Token r) r.value)
    (hs : s.val ⊆ FiniteBucketLegal D B b r) (ht : t.val ⊆ FiniteBucketLegal D B c r)
    (he : s = t) :
    (thresholdHigherChosen D B b r hn s hs).val = (thresholdHigherChosen D B c r hn t ht).val := by
  subst c
  subst t
  rfl

variable (P : ThresholdBottomPlan D e B) (hInf : ℵ₀ ≤ θ)
variable (hLabel : ∀ y, D.label (e y) = valency G y) (hEdge : GuestEdgeGuard D e)

def thresholdGuestStep (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → MenuCertifiedAt D e B s) :
    MenuCertifiedAt D e B r := by
  intro x hx hb
  by_cases h : r = bottomRank D
  · subst r
    exact ⟨P.pick x hx, P.admitted x hx⟩
  · have hlt : θ < r.value := (le_max_left _ _ |>.trans hx).lt_of_ne
      (fun he => h (eq_bottomRank D he.symm))
    let c := thresholdHigherChosen D B (occupiedEntry D (e x)) r hlt
      (guestBagsStep D e hInf hLabel r (menuPreviousBags D e B r low) x hx hb)
      (menuComponentTokens_legal D e B r low hEdge x hx hb
        (fun z hz => hb.trans_le (rankComponent_entry D e r x hx z hz).symm.le))
    exact ⟨c.val,c.property.1⟩

def thresholdGuestBags (r : DegreeCode κ) : MenuCertifiedAt D e B r :=
  LabeledNameGraph.tokenWF.fix (thresholdGuestStep D e B P hInf hLabel hEdge) r

theorem thresholdGuestBags_eq (r : DegreeCode κ) :
    thresholdGuestBags D e B P hInf hLabel hEdge r =
      thresholdGuestStep D e B P hInf hLabel hEdge r
        (fun s _ => thresholdGuestBags D e B P hInf hLabel hEdge s) :=
  WellFounded.fix_eq _ _ _

theorem thresholdGuestBags_bottom (x : V) (hx : D.g (e x) ≤ (bottomRank D).value)
    (hb : (bottomRank D).value < D.entry (e x)) :
    (thresholdGuestBags D e B P hInf hLabel hEdge (bottomRank D) x hx hb).val = P.pick x hx := by
  rw [thresholdGuestBags_eq]
  simp [thresholdGuestStep]

variable (r : DegreeCode κ) (x : V) (hx : D.g (e x) ≤ r.value) (hb : r.value < D.entry (e x))

def thresholdGuestAsked :=
  guestBagsStep D e hInf hLabel r
    (menuPreviousBags D e B r (fun s _ => thresholdGuestBags D e B P hInf hLabel hEdge s)) x hx hb

theorem thresholdGuestAsked_legal : (thresholdGuestAsked D e B P hInf hLabel hEdge r x hx hb).val ⊆
    FiniteBucketLegal D B (occupiedEntry D (e x)) r :=
  menuComponentTokens_legal D e B r _ hEdge x hx hb
    (fun z hz => hb.trans_le (rankComponent_entry D e r x hx z hz).symm.le)

theorem thresholdGuestBags_above (hn : θ < r.value) :
    (thresholdGuestBags D e B P hInf hLabel hEdge r x hx hb).val =
      (thresholdHigherChosen D B (occupiedEntry D (e x)) r hn
        (thresholdGuestAsked D e B P hInf hLabel hEdge r x hx hb)
        (thresholdGuestAsked_legal D e B P hInf hLabel hEdge r x hx hb)).val := by
  rw [thresholdGuestBags_eq]
  have hn' : r ≠ bottomRank D := fun he => hn.ne' (congrArg DegreeCode.value he |>.trans (bottomRank_value D))
  simp [thresholdGuestStep,hn',thresholdGuestAsked]

theorem thresholdGuest_contains :
    (thresholdGuestAsked D e B P hInf hLabel hEdge r x hx hb).val ⊆
      (thresholdGuestBags D e B P hInf hLabel hEdge r x hx hb).val.val := by
  by_cases h : r = bottomRank D
  · subst r
    rw [thresholdGuestBags_bottom]
    exact threshold_bottom_contains D e B P _ x hx
      (fun z hz => hb.trans_le (rankComponent_entry D e _ x hx z hz).symm.le)
  · have hn : θ < r.value := (le_max_left _ _ |>.trans hx).lt_of_ne
      (fun he => h (eq_bottomRank D he.symm))
    rw [thresholdGuestBags_above D e B P hInf hLabel hEdge r x hx hb hn]
    exact (thresholdHigherChosen D B (occupiedEntry D (e x)) r hn
        (thresholdGuestAsked D e B P hInf hLabel hEdge r x hx hb)
        (thresholdGuestAsked_legal D e B P hInf hLabel hEdge r x hx hb)).property.2

def thresholdGuestRaw (z : V) : D.RawCopies :=
  ⟨e z,fun r h hr => (thresholdGuestBags D e B P hInf hLabel hEdge r z h hr).val⟩

theorem thresholdGuestRaw_mem (z : V) :
    FiniteAdmitted D B (thresholdGuestRaw D e B P hInf hLabel hEdge z) := by
  intro r hr hb
  exact (thresholdGuestBags D e B P hInf hLabel hEdge r z hr hb).property

theorem thresholdGuest_common {x y : V} (hxy : G.Adj x y) :
    D.CommonBags (thresholdGuestRaw D e B P hInf hLabel hEdge x)
      (thresholdGuestRaw D e B P hInf hLabel hEdge y) := by
  intro he r hx hxb hy hyb
  change D.entry (e x) = D.entry (e y) at he
  change D.g (e x) ≤ r.value at hx
  change D.g (e y) ≤ r.value at hy
  change r.value < D.entry (e x) at hxb
  change r.value < D.entry (e y) at hyb
  change (thresholdGuestBags D e B P hInf hLabel hEdge r x hx hxb).val =
    (thresholdGuestBags D e B P hInf hLabel hEdge r y hy hyb).val
  have hC := rankComponent_adj_eq D e r hxy he hx hy
  by_cases h : r = bottomRank D
  · subst r
    exact (thresholdGuestBags_bottom D e B P hInf hLabel hEdge x hx hxb).trans
      ((P.common x hx y hy hC).trans (thresholdGuestBags_bottom D e B P hInf hLabel hEdge y hy hyb).symm)
  · have hn : θ < r.value := (le_max_left _ _ |>.trans hx).lt_of_ne
      (fun he => h (eq_bottomRank D he.symm))
    rw [thresholdGuestBags_above D e B P hInf hLabel hEdge r x hx hxb hn,
      thresholdGuestBags_above D e B P hInf hLabel hEdge r y hy hyb hn]
    apply thresholdHigherChosen_congr D B (Subtype.ext he)
    apply Subtype.ext
    exact exactRequestedTokens_congr D e r _ hC
      (fun z hz => hxb.trans_le (rankComponent_entry D e r x hx z hz).symm.le)
      (fun z hz => hyb.trans_le (rankComponent_entry D e r y hy z hz).symm.le)

theorem thresholdGuest_own {x y : V} (hxy : G.Adj x y) :
    D.OwnBagWitness (thresholdGuestRaw D e B P hInf hLabel hEdge x)
      (thresholdGuestRaw D e B P hInf hLabel hEdge y) := by
  intro hx
  let r := D.startSlot hx
  have hxr : D.g (e x) ≤ r.value := (D.startSlot_value hx).ge
  have hrb : r.value < D.entry (e x) := (D.startSlot_value hx).symm ▸ hx
  refine ⟨?_,?_⟩
  · change D.nameToken r (e y) ∈ (thresholdGuestBags D e B P hInf hLabel hEdge r x hxr hrb).val.val
    apply thresholdGuest_contains D e B P hInf hLabel hEdge r x hxr hrb
    exact Or.inl ⟨y,Or.inr (Set.mem_iUnion.mpr ⟨⟨x,rankComponent_root D e r x⟩,hxy⟩),rfl⟩
  · intro he hs
    change requestPrefix D e r
      (menuPreviousBags D e B r (fun s _ => thresholdGuestBags D e B P hInf hLabel hEdge s))
      y hs (hrb.trans_le he.symm.le) ∈ (thresholdGuestBags D e B P hInf hLabel hEdge r x hxr hrb).val.val
    apply thresholdGuest_contains D e B P hInf hLabel hEdge r x hxr hrb
    exact Or.inr ⟨⟨y,rankComponent_adj_mem D e r hxy he hxr hs.le,hs⟩,rfl⟩

theorem thresholdGuest_bottom (x : V) :
    D.BottomValid (thresholdGuestRaw D e B P hInf hLabel hEdge x) := by
  intro hx
  have hSub : D.bottomNeighbours (thresholdGuestRaw D e B P hInf hLabel hEdge x) hx ⊆
      e '' G.neighborSet x := by
    intro z hz
    obtain ⟨hAdj,hMem⟩ := hz
    let r := D.startSlot (D.low_listed hx)
    have hxr : D.g (e x) ≤ r.value := (D.startSlot_value (D.low_listed hx)).ge
    have hrb : r.value < D.entry (e x) :=
      (D.startSlot_value (D.low_listed hx)).symm ▸ D.low_listed hx
    have hr : r.value = θ := (D.startSlot_value (D.low_listed hx)).trans (max_eq_left hx.le)
    change D.nameToken r z ∈ (thresholdGuestBags D e B P hInf hLabel hEdge r x hxr hrb).val.val at hMem
    have aux (s : DegreeCode κ) (hxs : D.g (e x) ≤ s.value) (hsb : s.value < D.entry (e x))
        (hs : s = bottomRank D) :
        D.nameToken s z ∈ (thresholdGuestBags D e B P hInf hLabel hEdge s x hxs hsb).val.val →
          z ∈ e '' G.neighborSet x := by
      subst s
      rw [thresholdGuestBags_bottom]
      exact P.noFalse x hxs ((hLabel x).symm ▸ hx) z hAdj
    exact aux r hxr hrb (eq_bottomRank D hr) hMem
  exact ((Cardinal.mk_subtype_le_of_subset hSub).trans Cardinal.mk_image_le).trans_eq (hLabel x).symm

/-- Feed verified ambient valency preservation, not merely matching labels. -/
def thresholdGuestProfiles (keep : Set D.RawCopies)
    (hkeep : ∀ x, thresholdGuestRaw D e B P hInf hLabel hEdge x ∈ keep) : D.GuestProfiles keep e where
  profile x := (thresholdGuestRaw D e B P hInf hLabel hEdge x).2
  kept := hkeep
  bottom := thresholdGuest_bottom D e B P hInf hLabel hEdge
  order := fun hxy => ⟨fun h => hEdge hxy h,fun h => hEdge (G.symm.symm _ _ hxy) h⟩
  common := thresholdGuest_common D e B P hInf hLabel hEdge
  own := thresholdGuest_own D e B P hInf hLabel hEdge

#print axioms thresholdGuestProfiles
end
end IU.ValencyUpper

@[expose] public section
open scoped Cardinal
namespace IU.ValencyUpper
open IU.Root IU.Root.DegreeThreshold
noncomputable section

variable {N V I Z : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) {G : SimpleGraph V} (e : G ↪g D.graph)
variable (hInf : ℵ₀ ≤ θ) (hLabel : ∀ x, D.label (e x) = valency G x) (hEdge : GuestEdgeGuard D e)

include hLabel in
theorem bottom_eligible_low {x : V} (hx : valency G x < θ) :
    D.g (e x) ≤ (bottomRank D).value := by
  rw [bottomRank_value,LabeledNameGraph.g,hLabel]
  exact max_le le_rfl hx.le

theorem rankComponent_eq_of_mem (r : DegreeCode κ) {x y : V}
    (hx : D.g (e x) ≤ r.value) (hy : y ∈ rankComponent D e r x) :
    rankComponent D e r y = rankComponent D e r x := by
  have he := rankComponent_entry D e r x hx y hy
  change guestComponent D e (D.entry (e y)) r.value y =
    guestComponent D e (D.entry (e x)) r.value x
  rw [he]
  ext z
  change (boundedEntryGraph D e (D.entry (e x)) r.value).Reachable y z ↔ _
  exact ⟨fun hz => hy.trans hz,fun hz => hy.symm.trans hz⟩

def ThresholdBagWorks (C : Set V) (s : SmallSubset (D.Token (bottomRank D)) (bottomRank D).value) : Prop :=
  (∀ y ∈ C ∪ boundary (G := G) C, D.nameToken (bottomRank D) (e y) ∈ s.val) ∧
  ∀ y ∈ C, valency G y < θ → ∀ z, D.graph.Adj (e y) z →
    D.nameToken (bottomRank D) z ∈ s.val → z ∈ e '' G.neighborSet y

theorem actualBottom_threshold_image (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) :
    (actualBottomRequest D e hInf hLabel hEdge x hx).val.val =
    (fun y => D.nameToken (bottomRank D) (e y)) '' (rankComponent D e (bottomRank D) x ∪
      boundary (G := G) (rankComponent D e (bottomRank D) x)) := by
  have hr : (bottomRank D).value < D.entry (e x) := by
    rw [bottomRank_value]
    exact D.theta_lt_entry (e x)
  change exactRequestedTokens D e (bottomRank D) (bottomPast D e)
    (rankComponent D e (bottomRank D) x) (fun z hz => hr.trans_le
      (rankComponent_entry D e (bottomRank D) x hx z hz).symm.le) = _
  exact bottom_requested_past_irrelevant D e _ _ _

theorem actualBottom_threshold_works (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) :
    ThresholdBagWorks D e (rankComponent D e (bottomRank D) x)
      (actualBottomRequest D e hInf hLabel hEdge x hx).val := by
  constructor
  · intro y hy
    rw [actualBottom_threshold_image]
    exact ⟨y,hy,rfl⟩
  · intro y _ _ z hz hm
    rw [actualBottom_threshold_image] at hm
    obtain ⟨v,_,he⟩ := hm
    have he' := D.nameToken_injective _ he
    exact ⟨v,e.map_adj_iff.mp (he'.symm ▸ hz),he'⟩

theorem threshold_cast {a b : Cardinal.{u}} (he : a = b) (s : ExactBottomPool D a) :
    (cast (congrArg (fun v => (ExactBottomPool D v : Type u)) he) s).val = s.val := by
  subst b
  rfl

variable (i : N → I) (b : I → Cardinal.{u}) (he : ∀ z, D.entry z = b (i z))
variable (enc : ∀ j, ExactBottomPool D (b j) ↪ Z)

def markedSlot (j : I) (x : {x : V // i (e x) = j ∧ valency G x < θ}) :
    ExactBottomPool D (b j) :=
  requestedBottomAt D i b he e hInf hLabel hEdge j
    ⟨x.val,x.property.1,bottom_eligible_low D e hLabel x.property.2⟩

def markedRequest (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j) : SmallMenu Z I b :=
  fun j => ⟨Set.range (fun x => enc j (markedSlot D e hInf hLabel hEdge i b he j x)),
    Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le_of_subset
      (p := fun x => i (e x) = j ∧ valency G x < θ) (q := fun x => i (e x) = j)
      fun _ h => h.1).trans (hGuest j))⟩

theorem markedRequest_union_le {ρ : Cardinal.{u}}
    (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j)
    (hLow : Cardinal.mk (LowVertices G (τ := θ)) ≤ ρ) :
    Cardinal.mk (markedRequest D e hInf hLabel hEdge i b he enc hGuest).Union ≤ ρ := by
  let code (x : LowVertices G (τ := θ)) : Z :=
    enc (i (e x.val)) (markedSlot D e hInf hLabel hEdge i b he (i (e x.val)) ⟨x.val,rfl,x.property⟩)
  have hs : (markedRequest D e hInf hLabel hEdge i b he enc hGuest).Union ⊆ Set.range code := by
    intro z hz
    obtain ⟨j,x,hx⟩ := Set.mem_iUnion.mp hz
    change enc j (markedSlot D e hInf hLabel hEdge i b he j x) = z at hx
    rcases x with ⟨x,hxj,hlow⟩
    subst j
    exact ⟨⟨x,hlow⟩,hx⟩
  exact (Cardinal.mk_le_mk_of_subset hs).trans (Cardinal.mk_range_le.trans hLow)

variable (hb : ∀ j, θ ≤ b j) (hbκ : ∀ j, b j < κ)
variable (hN : ∀ j, Cardinal.mk {z : N | D.entry z ≤ b j} ≤ b j)
variable (hSup : (⨆ j : ULift.{u} ℕ, ladderCard θ j.down) = κ)

include hInf hb hbκ hN hSup in
theorem bottomCofinal_exists (j : I) :
    ∃ A : BottomChoice D (b j), ∀ s : ExactBottomPool D (b j),
      ∃ t ∈ A.val, s.val.val ⊆ t.val.val := by
  have hU : Cardinal.mk (bottomTokenPool D (b j)) ≤ b j :=
    Cardinal.mk_image_le.trans (hN j)
  have hSmall := finite_ladder_carrier_cover (κ := κ) hInf (hb j) (hbκ j) hSup
    (bottomRank D).value (bottomRank_value D).ge (bottomTokenPool D (b j)) hU
  obtain ⟨R,hLegal,hCov⟩ := lift_cofinal_bags (bottomTokenPool D (b j)) hSmall
  let F (s : R.bank) : ExactBottomPool D (b j) := ⟨s.val,hLegal s.val s.property⟩
  refine ⟨⟨Set.range F,Cardinal.mk_range_le.trans R.count⟩,fun s => ?_⟩
  obtain ⟨t,ht,hst⟩ := hCov s.val s.property
  exact ⟨F ⟨t,ht⟩,⟨⟨t,ht⟩,rfl⟩,hst⟩

def augmentMarked (A : SmallMenu Z I b) : IndependentMenu (fun j => ExactBottomPool D (b j)) b :=
  fun j => ⟨(smallPreimage (enc j) (A j)).val ∪ (bottomCofinal_exists D hInf b hb hbκ hN hSup j).choose.val,
    ((Cardinal.mk_union_le _ _).trans (add_le_add (smallPreimage (enc j) (A j)).property
      (bottomCofinal_exists D hInf b hb hbκ hN hSup j).choose.property)).trans_eq
      (Cardinal.add_eq_self (hInf.trans (hb j)))⟩

variable (A : SmallMenu Z I b)
variable (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j)
variable (hA : (markedRequest D e hInf hLabel hEdge i b he enc hGuest).Covers A)

include he hGuest hA in
theorem selectedMarked_exists (hUnique : Function.Injective b) (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) :
    ∃ s ∈ (augmentMarked D hInf b enc hb hbκ hN hSup A (i (e x))).val,
      ThresholdBagWorks D e (rankComponent D e (bottomRank D) x) s.val := by
  let j := i (e x)
  let C := rankComponent D e (bottomRank D) x
  by_cases hMarked : ∃ y ∈ C, valency G y < θ
  · obtain ⟨y,hy,hLow⟩ := hMarked
    have hEq := rankComponent_eq_of_mem D e (bottomRank D) hx hy
    have hIndex : i (e y) = j := by
      apply hUnique
      exact (he (e y)).symm.trans ((rankComponent_entry D e (bottomRank D) x hx y hy).trans (he (e x)))
    let w := markedSlot D e hInf hLabel hEdge i b he j ⟨y,hIndex,hLow⟩
    refine ⟨w,Or.inl (hA j ?_),?_⟩
    · exact ⟨⟨y,hIndex,hLow⟩,rfl⟩
    · have he' : D.entry (e y) = b j := (he (e y)).trans (congrArg b hIndex)
      change ThresholdBagWorks D e C
        (cast (congrArg (fun a => (ExactBottomPool D a : Type u)) he')
          (actualBottomRequest D e hInf hLabel hEdge y (bottom_eligible_low D e hLabel hLow))).val
      rw [threshold_cast D he']
      have H := actualBottom_threshold_works D e hInf hLabel hEdge y (bottom_eligible_low D e hLabel hLow)
      rw [hEq] at H
      exact H
  · let s : ExactBottomPool D (b j) :=
      cast (congrArg (fun a => (ExactBottomPool D a : Type u)) (he (e x)))
        (actualBottomRequest D e hInf hLabel hEdge x hx)
    obtain ⟨t,ht,hst⟩ := (bottomCofinal_exists D hInf b hb hbκ hN hSup j).choose_spec s
    refine ⟨t,Or.inr ht,⟨?_,?_⟩⟩
    · intro y hy
      apply hst
      change _ ∈ (cast (congrArg (fun a => (ExactBottomPool D a : Type u)) (he (e x)))
        (actualBottomRequest D e hInf hLabel hEdge x hx)).val.val
      rw [threshold_cast D (he (e x))]
      exact (actualBottom_threshold_works D e hInf hLabel hEdge x hx).1 y hy
    · intro y hy hlow
      exact (hMarked ⟨y,hy,hlow⟩).elim

variable (hUnique : Function.Injective b)

include he hGuest hA hUnique in
theorem selectedMarked_in_bank (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) :
    let B := indexedFiniteBanks D i b (augmentMarked D hInf b enc hb hbκ hN hSup A) he hInf hb hbκ hN hSup
    ∃ s ∈ finiteBankOf D B (e x) (bottomRank D),
      ThresholdBagWorks D e (rankComponent D e (bottomRank D) x) s := by
  let R := augmentMarked D hInf b enc hb hbκ hN hSup A
  let B := indexedFiniteBanks D i b R he hInf hb hbκ hN hSup
  obtain ⟨s,hs,hWorks⟩ := selectedMarked_exists D e hInf hLabel hEdge i b he enc hb hbκ hN hSup A
    hGuest hA hUnique x hx
  refine ⟨s.val,?_ ,hWorks⟩
  change s.val ∈ ((B.atEntry (occupiedEntry D (e x))).atRank (bottomRank D)).bank
  rw [(B.atEntry (occupiedEntry D (e x))).bottom_bank]
  exact ⟨cast (congrArg (fun u => (ExactBottomPool D u : Type u)) ((he (e x)).symm)) s,
    (indexedBottomChoice_mem D i b R he hUnique (occupiedEntry D (e x)) (i (e x))
      ((he (e x)).symm) _).mpr (by simpa using hs),
    threshold_cast D ((he (e x)).symm) s⟩

def chooseCoherentBottom (S : Set (SmallSubset (D.Token (bottomRank D)) (bottomRank D).value))
    (C : Set V) (h : ∃ s ∈ S, ThresholdBagWorks D e C s) :=
  h.choose

theorem chooseCoherentBottom_congr
    {S T : Set (SmallSubset (D.Token (bottomRank D)) (bottomRank D).value)}
    {C C' : Set V} (hS : S = T) (hC : C = C')
    (h : ∃ s ∈ S, ThresholdBagWorks D e C s) (h' : ∃ s ∈ T, ThresholdBagWorks D e C' s) :
    chooseCoherentBottom D e S C h = chooseCoherentBottom D e T C' h' := by
  subst T
  subst C'
  rfl

include he hGuest hA hUnique in
def thresholdPlanOfMenu :
    ThresholdBottomPlan D e
      (indexedFiniteBanks D i b (augmentMarked D hInf b enc hb hbκ hN hSup A) he hInf hb hbκ hN hSup) := by
  let B := indexedFiniteBanks D i b (augmentMarked D hInf b enc hb hbκ hN hSup A) he hInf hb hbκ hN hSup
  have H := selectedMarked_in_bank D e hInf hLabel hEdge i b he enc hb hbκ hN hSup A hGuest hA hUnique
  let pick (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) :=
    chooseCoherentBottom D e (finiteBankOf D B (e x) (bottomRank D))
      (rankComponent D e (bottomRank D) x) (H x hx)
  refine ⟨pick,fun x hx => (H x hx).choose_spec.1,?_ ,?_ ,?_⟩
  · intro x hx y hy hC
    have hEnt : D.entry (e x) = D.entry (e y) :=
      (rankComponent_entry D e (bottomRank D) x hx y
        (hC.symm ▸ rankComponent_root D e (bottomRank D) y)).symm
    exact chooseCoherentBottom_congr D e (finiteBankOf_congr D B hEnt _) hC (H x hx) (H y hy)
  · exact fun x hx y hy => (H x hx).choose_spec.2.1 y hy
  · exact fun x hx hlow z ha hm =>
      (H x hx).choose_spec.2.2 x (rankComponent_root D e (bottomRank D) x) hlow z ha hm
end

section ThresholdCounted
variable {N I Z : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) (i : N → I) (b : I → Cardinal.{u})
variable (he : ∀ z, D.entry z = b (i z)) (enc : ∀ j, ExactBottomPool D (b j) ↪ Z)

include he enc in
theorem finite_threshold_bottom_bank (ρ q : Cardinal.{u})
    (hInf : ℵ₀ ≤ θ) (hI : Cardinal.mk I ≤ θ) (hUnique : Function.Injective b)
    (hb : ∀ j, θ ≤ b j) (hbκ : ∀ j, b j < κ)
    (hN : ∀ j, Cardinal.mk {z : N | D.entry z ≤ b j} ≤ b j)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard θ j.down) = κ)
    (hBottomMenu : SmallMenuCover Z I b ρ q) :
    ∃ E : CountedCappedFamily κ q,
      ∀ (W : Type u) (H : SimpleGraph W) (f : H ↪g D.graph)
        (_hLabel : ∀ x, D.label (f x) = valency H x) (_hEdge : GuestEdgeGuard D f)
        (_hGuest : ∀ j, Cardinal.mk {x : W // i (f x) = j} ≤ b j)
        (_hLow : Cardinal.mk (LowVertices H (τ := θ)) ≤ ρ), E.Covers H := by
  obtain ⟨T,hT,hCov⟩ := hBottomMenu
  let B (A : T) := indexedFiniteBanks D i b (augmentMarked D hInf b enc hb hbκ hN hSup A.val)
    he hInf hb hbκ hN hSup
  let keep (A : T) : Set D.RawCopies := {z | FiniteAdmitted D (B A) z}
  have hCopies (A : T) (j : I) : Cardinal.mk {z : keep A // i z.val.1 = j} ≤ b j := by
    let f (z : {z : keep A // i z.val.1 = j}) : FiniteEntryCopies D (B A) i j :=
      ⟨z.val.val,z.property,z.val.property⟩
    have hf : Function.Injective f := by
      intro x y h
      exact Subtype.ext (Subtype.ext
        (congrArg (fun z : FiniteEntryCopies D (B A) i j => z.val) h))
    exact (Cardinal.mk_le_of_injective hf).trans
      (mk_finiteEntryCopies_le D (B A) i b he hN (fun j => hInf.trans (hb j)) hSup j)
  have hPrefix (A : T) (r : Cardinal.{u}) (hr : θ ≤ r) :
      Cardinal.mk {z : keep A // D.entry z.val.1 ≤ r} ≤ r :=
    D.retained_prefix_of_per_entry (keep A) i b he hInf hI (hCopies A) hr
  have hWhole (A : T) : Cardinal.mk (keep A) ≤ κ := by
    let f (z : keep A) : {z : keep A // D.entry z.val.1 ≤ κ} :=
      ⟨z,(D.entry_lt_cap z.val.1).le⟩
    exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ h => congrArg (fun z :
      {z : keep A // D.entry z.val.1 ≤ κ} => z.val) h)).trans (hPrefix A κ D.theta_lt_cap.le)
  let E : CountedCappedFamily κ q := {
    Index := T
    count := hT
    Carrier := fun A => D.CappedCopies (keep A)
    graph := fun A => D.cappedCopyGraph (keep A)
    size := fun A => D.mk_cappedCopy_le (hWhole A)
    degree := fun A => D.cappedCopy_strict (fun r hr _ => hPrefix A r hr) }
  refine ⟨E,fun W H f hLabel hEdge hGuest hLow => ?_⟩
  let req := markedRequest D f hInf hLabel hEdge i b he enc hGuest
  have hReq : Cardinal.mk req.Union ≤ ρ :=
    markedRequest_union_le D f hInf hLabel hEdge i b he enc hGuest hLow
  obtain ⟨A,ha,hA⟩ := hCov ⟨req,hReq⟩
  let a : T := ⟨A,ha⟩
  let plan := thresholdPlanOfMenu D f hInf hLabel hEdge i b he enc hb hbκ hN hSup A hGuest hA hUnique
  let F := thresholdGuestProfiles D f (B a) plan hInf hLabel hEdge (keep a)
    (fun x => thresholdGuestRaw_mem D f (B a) plan hInf hLabel hEdge x)
  exact ⟨a,F.embed D,F.embed_preserves_valency D (fun r hr _ => hPrefix a r hr) hLabel⟩


end ThresholdCounted
end IU.ValencyUpper

@[expose] public section
open scoped Cardinal
namespace IU.ValencyUpper
open IU.Root IU.Root.DegreeThreshold
noncomputable section

theorem fixed_ordinary_tuple_threshold_large_upper
    (α : Ordinal.{u}) (θ k p ρ q : Cardinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hθ : ℵ₀ + α.card ≤ θ) (hθk : θ < k) (hk : k < ℵ_ α) (hkp : k = Order.succ p)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = ℵ_ α)
    (hLarge : ℵ_ α < (2 : Cardinal.{u}) ^ θ)
    (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ θ)
    (hρ : ρ ≤ ℵ_ α) (hGlobal : GlobalSubsetCover Z ρ (ℵ_ α) q)
    (U : ∀ i : SuccessorEntry (ℵ_ α) k, SimpleGraph (entryScale i).ord.ToType) :
    ∃ E : CountedCappedFamily (ℵ_ α) q,
      ∀ (V : Type u) (G : SimpleGraph V) (hV : Cardinal.mk V ≤ ℵ_ α)
        (_hd : ∀ x, valency G x < ℵ_ α)
        (_coord : ∀ i, G.induce (filteredLevel (graphEnumeration G (ℵ_ α) hV) (entryScale i)) ↪g U i)
        (_hLow : Cardinal.mk (LowVertices G (τ := θ)) ≤ ρ), E.Covers G := by
  have hω : (ℵ₀ : Cardinal.{u}) ≤ θ := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  have hRank := (mk_degreeCode_aleph_le α).trans hθ
  let S := SuccessorEntry (ℵ_ α) k
  let b := entryScale (κ := ℵ_ α) (k := k)
  let P := (finiteLadderAddressPools hω hθk.le hSup).val
  have hNames (j : S) : Cardinal.mk (VertexName P (ℵ_ α) j) ≤ b j :=
    mk_vertexName_le_finite_ladder P j hω hθk.le hSup hRank
      (fun a h => (finiteLadderAddressPools hω hθk.le hSup).property a j h)
  let A : NameMenu P (ℵ_ α) := fun j => ⟨Set.univ,Cardinal.mk_univ.trans_le (hNames j)⟩
  let D := firstThinnedLabels P U A hθk hk
  let i (z : selectedNames P A) : S := z.val.1
  have he (z : selectedNames P A) : D.entry z = b (i z) := rfl
  have hI := successorEntry_mk_le α θ k hθ
  have hCountable := mk_ladder_entry_le_aleph0 hSup hθk.le
  have hθb (j : S) : θ ≤ b j := hθk.le.trans j.property.1
  have hbκ (j : S) : b j < ℵ_ α := j.val.value_lt
  have hN (j : S) : Cardinal.mk {z : selectedNames P A | D.entry z ≤ b j} ≤ b j :=
    mk_selected_through_le P A (hω.trans (hθb j)) (hI.trans (hθb j))
  have hBottom (j : S) : Cardinal.mk (ExactBottomPool D (b j)) ≤ (2 : Cardinal.{u}) ^ θ :=
    finiteLadder_bottom_pool_le D (b j) hω (hN j) ((hbκ j).trans hLarge).le
  let enc (j : S) : ExactBottomPool D (b j) ↪ Z :=
    Classical.choice ((Cardinal.le_def _ _).mp ((hBottom j).trans_eq hZ.symm))
  have hMenu : SmallMenuCover Z S b ρ q :=
    (finite_successor_reals_menu_equality θ (ℵ_ α) ρ q Z S b hω hZ hρ hCountable
      hθb (fun j => (hbκ j).le) hSup (successor_tail_iSup hκ hk)
      (fun h => (h.not_ge hLarge.le).elim)).mpr hGlobal
  obtain ⟨E,hAll⟩ := finite_threshold_bottom_bank D i b he enc ρ q
    hω hI entryScale_injective hθb hbκ hN hSup hMenu
  refine ⟨E,fun V G hV hd coord hLow => ?_⟩
  let F := filtrationReadbackInput G (ℵ_ α) k p hκ hk (hω.trans hθk.le) hkp hV hd U coord
  have hA : ∀ j, (F.requiredNames j).val ⊆ (A j).val := fun j => Set.subset_univ _
  let f : G ↪g D.graph := F.embedInSelected entryScale_injective A hA
  have hLabel : ∀ x, D.label (f x) = valency G x :=
    F.embedInSelected_label entryScale_injective A hA
  have hEdge : GuestEdgeGuard D f := by
    intro x y hxy hlt
    have hx : D.graph.Adj (f x) (f y) := f.map_adj_iff.mpr hxy
    have hj : (nameGraph P U (ℵ_ α)).Adj (f x).val (f y).val := hx
    rcases hj with ⟨he',_⟩ | ⟨_,hd,_⟩ | ⟨h',_,_⟩
    · exact False.elim (hlt.ne (congrArg entryScale he'))
    · exact hd
    · exact False.elim (hlt.not_ge h'.le)
  have hGuest (j : S) : Cardinal.mk {x : V // i (f x) = j} ≤ b j := by
    let g (x : {x : V // i (f x) = j}) : F.layer j :=
      ⟨x.val,F.layer_mono ((congrArg entryScale x.property).le) (F.entry_mem x.val)⟩
    exact (Cardinal.mk_le_of_injective (f := g) (fun _ _ h =>
      Subtype.ext (congrArg (fun x : F.layer j => x.val) h))).trans (F.layer_size j)
  exact hAll V G f hLabel hEdge hGuest hLow


#print axioms fixed_ordinary_tuple_threshold_large_upper

end
end IU.ValencyUpper
@[expose] public section
open scoped Cardinal
namespace IU.Root.GlobalValency
open IU.ValencyUpper DegreeThreshold OneCut
noncomputable section

abbrev DescPool (κ θ k : Cardinal.{u}) (j : SuccessorEntry κ k) :=
  ((entryScale j) ^ θ).ord.ToType

structure DescTuple (κ θ k : Cardinal.{u}) where
  menu : IndependentMenu (DescPool κ θ k) entryScale

instance (κ θ k : Cardinal.{u}) : Preorder (DescTuple κ θ k) where
  le a b := ∀ j, (a.menu j).val ⊆ (b.menu j).val
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ h g j := (h j).trans (g j)

def DescCover (κ θ k q : Cardinal.{u}) : Prop :=
  IndependentMenuCover (DescPool κ θ k) entryScale q

theorem descCof_iff {κ θ k q : Cardinal.{u}} :
    Order.cof (DescTuple κ θ k) ≤ q ↔ DescCover κ θ k q := by
  rw [orderCof_le_iff_cofinalAt]
  exact ⟨cofinalAt_of_coding (fun s => (⟨s⟩ : DescTuple κ θ k)) (DescTuple.menu) (fun _ _ h => h) q,
    cofinalAt_of_coding (DescTuple.menu) (fun s => (⟨s⟩ : DescTuple κ θ k)) (fun _ _ h => h) q⟩

def DescriptionMinimum (κ θ : Cardinal.{u}) : Cardinal.{u} :=
  ⨅ k : {k : Cardinal.{u} // θ < k ∧ k < κ}, Order.cof (DescTuple κ θ k.val)

theorem description_minimum_attained {κ θ : Cardinal.{u}} (hκ : κ.IsSingular) (hθ : θ < κ) :
    ∃ k : {k : Cardinal.{u} // θ < k ∧ k < κ},
      Order.cof (DescTuple κ θ k.val) = DescriptionMinimum κ θ := by
  let _ : Nonempty {k : Cardinal.{u} // θ < k ∧ k < κ} :=
    ⟨⟨Order.succ θ,Order.lt_succ θ,hκ.isSuccLimit.succ_lt hθ⟩⟩
  exact ciInf_mem (fun k : {k : Cardinal.{u} // θ < k ∧ k < κ} => Order.cof (DescTuple κ θ k.val))

def embedTail {κ k l : Cardinal.{u}} (h : k ≤ l) : SuccessorEntry κ l ↪ SuccessorEntry κ k :=
  ⟨fun i => ⟨i.val,h.trans i.property.1,i.property.2⟩,
   fun _ _ hh => Subtype.ext (congrArg (fun z : SuccessorEntry κ k => z.val) hh)⟩

theorem descCover_restrict {κ θ k l q : Cardinal.{u}} (h : k ≤ l)
    (H : DescCover κ θ k q) : DescCover κ θ l q :=
  independent_menu_cover_restrict (embedTail h) (fun _ => Equiv.refl _) (fun _ => rfl) H

def Families.AsGraphs {κ q : Cardinal.{u}} (E : CountedCappedFamily κ q) (i : E.Index) : CappedGraph κ :=
  ⟨GraphCode.ofGraph (E.graph i) (E.size i),fun x =>
    (valency_iso (GraphCode.normalIso (E.graph i) (E.size i)).symm x).trans_lt
      (E.degree i ((GraphCode.normalIso (E.graph i) (E.size i)).symm x))⟩

theorem counted_to_internal {κ q : Cardinal.{u}} (E : CountedCappedFamily κ q)
    (h : ∀ G : CappedGraph κ, E.Covers G.val.graph) : AllInternalCover κ q := by
  refine ⟨Set.range (Families.AsGraphs E),Cardinal.mk_range_le.trans E.count,fun G => ?_⟩
  obtain ⟨i,e,he⟩ := h G
  let g := GraphCode.normalIso (E.graph i) (E.size i)
  exact ⟨Families.AsGraphs E i,⟨i,rfl⟩,g.toEmbedding.comp e,
    fun x => (he x).trans (valency_iso g (e x)),fun h => Bool.noConfusion h⟩

theorem pooling_max {κ c q : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hpos : 1 ≤ max c q)
    (E : CountedCappedFamily κ (c*q))
    (h : ∀ G : CappedGraph κ, E.Covers G.val.graph) : AllInternalCover κ (max c q) := by
  by_cases hi : ℵ₀ ≤ max c q
  · have hp := (mul_le_mul' (le_max_left c q) (le_max_right c q)).trans_eq (Cardinal.mul_eq_self hi)
    exact counted_to_internal (E.widen hp) h
  · have hz : Cardinal.mk E.Index ≤ κ := E.count.trans
      ((mul_le_mul' ((le_max_left c q).trans ((le_of_not_ge hi).trans hκ))
        ((le_max_right c q).trans ((le_of_not_ge hi).trans hκ))).trans_eq
          (Cardinal.mul_eq_self hκ))
    exact counted_to_internal ((wrhoPoolAtOne hκ E hz).widen hpos)
      (fun G => wrhoPoolAtOne_covers hκ E hz (h G))

theorem graph_tuple_assembly (α : Ordinal.{u}) (θ k p c q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ)
    (hθk : θ < k) (hk : k < ℵ_ α) (hkp : k = Order.succ p)
    (hSmall : ∀ j : SuccessorEntry (ℵ_ α) k, (entryScale j) ^ θ < ℵ_ α)
    (hL : DescCover (ℵ_ α) θ k q)
    (hC : CofinalAt (fun (A B : OrdinaryWrhoTuple (ℵ_ α) k) => A ≤ B) c) :
    AllInternalCover (ℵ_ α) (max c q) := by
  obtain ⟨T,hT,hCov⟩ := hC
  have perTuple (a : T) := fixed_ordinary_tuple_exact_small_power_upper α θ k p q hκ hθ hθk hk hkp
    hSmall hL (paddedWrhoOrdinaryGraph a.val)
  let F (a : T) := (perTuple a).choose
  refine pooling_max hκ.aleph0_le ((independent_menu_cover_one_le hL).trans (le_max_right c q))
    (wrhoFusedFamilies hT F) (fun G => ?_)
  let E := graphEnumeration G.val.graph (ℵ_ α) G.val.cardVertsLe
  let sz (j : SuccessorEntry (ℵ_ α) k) :
      Cardinal.mk (filteredLevel E (entryScale j)) ≤ entryScale j :=
    mk_filteredLevel_le E (((le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ).trans
      (hθk.le.trans j.property.1))
  let X : OrdinaryWrhoTuple (ℵ_ α) k :=
    fun j => GraphCode.ofGraph (G.val.graph.induce (filteredLevel E (entryScale j))) (sz j)
  obtain ⟨a,ha,hXA⟩ := hCov X
  let a' : T := ⟨a,ha⟩
  have hCoord (j : SuccessorEntry (ℵ_ α) k) :
      G.val.graph.induce (filteredLevel E (entryScale j)) ↪g paddedWrhoOrdinaryGraph a j :=
    (SimpleGraph.Embedding.map (paddedWrhoOrdinaryEmbedding (a j)) (a j).graph).comp
      ((Classical.choice (hXA j)).comp (GraphCode.normalIso _ (sz j)).toEmbedding)
  exact wrhoFusedFamilies_covers hT F a' ((perTuple a').choose_spec G.val.verts G.val.graph
    G.val.cardVertsLe G.property hCoord)

theorem small_power_singular_upper (α : Ordinal.{u}) (θ : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (h : ∃ k < ℵ_ α, ∀ j : SuccessorEntry (ℵ_ α) k, (entryScale j) ^ θ < ℵ_ α) :
    AllInternalCover (ℵ_ α) (max (ordinaryWrhoTailMinimum (ℵ_ α)) (DescriptionMinimum (ℵ_ α) θ)) := by
  obtain ⟨kS,hS,hSmall⟩ := h
  obtain ⟨kC,hC⟩ := ordinaryWrhoTailMinimum_attained (ℵ_ α) hκ.pos
  obtain ⟨kL,hL⟩ := description_minimum_attained hκ hθκ
  let p := max kS (max kC.val kL.val)
  have hp : p < ℵ_ α := max_lt hS (max_lt kC.property kL.property.2)
  let k := Order.succ p
  have hK : k < ℵ_ α := hκ.isSuccLimit.succ_lt hp
  have hkp : p ≤ k := Order.le_succ p
  have hCL : kC.val ≤ k := (le_max_left kC.val kL.val).trans ((le_max_right kS _).trans hkp)
  have hLL : kL.val ≤ k := (le_max_right kC.val kL.val).trans ((le_max_right kS _).trans hkp)
  have hSL : kS ≤ k := (le_max_left kS _).trans hkp
  exact graph_tuple_assembly α θ k p _ _ hκ hθ (kL.property.1.trans_le hLL) hK rfl
    (fun j => hSmall ((embedTail hSL) j))
    (descCover_restrict hLL (descCof_iff.mp hL.le))
    (ordinaryWrhoTail_cover_restrict hCL ((orderCof_le_iff_cofinalAt _).mp hC.le))

theorem absorb_root_factor {κ n q : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hn : n = 1 ∨ κ < n) (hpos : 1 ≤ q) (h : n ≤ q * κ) : n ≤ q := by
  rcases hn with he|hκn
  · exact he.trans_le hpos
  · by_contra! hq
    exact (not_le_of_gt (Cardinal.mul_lt_of_lt (hκ.trans hκn.le) hq hκn)) h

theorem high_cover_positive {κ θ q : Cardinal.{u}} (h : HighInternalCover κ θ q) : 1 ≤ q := by
  obtain ⟨E,hE,hcov⟩ := h
  let G : HighGuest κ θ := ⟨⟨⟨∅,⊥⟩,fun x => x.property.elim⟩,fun x => x.property.elim⟩
  obtain ⟨Y,hY,_⟩ := hcov G
  exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨Y,hY⟩⟩)).trans hE

theorem high_graph_tail_lower (α : Ordinal.{u}) (θ q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (h : HighInternalCover (ℵ_ α) θ q) : ordinaryWrhoTailMinimum (ℵ_ α) ≤ q := by
  let κ := ℵ_ α
  let k : Set.Iio κ := ⟨Order.succ θ,hκ.isSuccLimit.succ_lt hθκ⟩
  let I := SuccessorEntry κ k.val
  let b := entryScale (κ := κ) (k := k.val)
  have hθω := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  have hkb (i : I) : θ ≤ b i := (Order.le_succ θ).trans i.property.1
  have s : Scales I κ b := ⟨hκ.aleph0_le,fun i => hθω.trans (hkb i),fun i => i.val.value_lt,
    fun i => (successorEntry_mk_le α θ k.val hθ).trans (hkb i),
    successor_tail_iSup hκ k.property⟩
  let _ : Nonempty I := by
    have hp : (0 : Cardinal.{u}) < ⨆ i, b i := hκ.pos.trans_eq s.cofinal.symm
    obtain ⟨i,_⟩ := exists_lt_of_lt_ciSup' hp
    exact ⟨i⟩
  have hc := (ciInf_le' (fun t : Set.Iio κ => Order.cof (OrdinaryWrhoTuple κ t.val)) k).trans
    (high_root_product s hθω hkb h)
  exact absorb_root_factor hκ.aleph0_le (successor_C_dichotomy hκ) (high_cover_positive h) hc

theorem bip_graph_tail_lower (α : Ordinal.{u}) (θ q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (h : BipCover (ℵ_ α) q) : ordinaryWrhoTailMinimum (ℵ_ α) ≤ q := by
  let δ := (ℵ_ α).ord.cof
  exact high_graph_tail_lower α (max θ δ) q hκ (hθ.trans (le_max_left _ _))
    (max_lt hθκ hκ.cof_ord_lt)
    (high_restrict (le_max_right θ δ) (balanced_governs_high hκ (bip_cover_restrict_balanced h)))

theorem graph_tail_lower (α : Ordinal.{u}) (θ q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (h : AllInternalCover (ℵ_ α) q) : ordinaryWrhoTailMinimum (ℵ_ α) ≤ q :=
  bip_graph_tail_lower α θ q hκ hθ hθκ (all_governs_bip h)

def EventualPower (κ θ : Cardinal.{u}) : Prop :=
  ∃ k < κ, ∀ j : SuccessorEntry κ k, (entryScale j) ^ θ = entryScale j

theorem desc_at_one {κ θ k : Cardinal.{u}}
    (hPow : ∀ j : SuccessorEntry κ k, (entryScale j) ^ θ ≤ entryScale j) :
    DescCover κ θ k 1 := by
  let b := entryScale (κ := κ) (k := k)
  let U : IndependentMenu (DescPool κ θ k) b :=
    fun j => ⟨Set.univ,Cardinal.mk_univ.trans_le ((Cardinal.mk_ord_toType _).trans_le (hPow j))⟩
  exact ⟨{U},(Cardinal.mk_singleton U).le,fun m => ⟨U,Set.mem_singleton _,fun j => Set.subset_univ _⟩⟩

theorem description_minimum_le_one {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hθ : θ < κ) (hPow : EventualPower κ θ) : DescriptionMinimum κ θ ≤ 1 := by
  obtain ⟨k₀,hk₀,hb⟩ := hPow
  let k : {k : Cardinal.{u} // θ < k ∧ k < κ} :=
    ⟨max k₀ (Order.succ θ),(Order.lt_succ θ).trans_le (le_max_right _ _),
      max_lt hk₀ (hκ.isSuccLimit.succ_lt hθ)⟩
  have hi (j : SuccessorEntry κ k.val) : (entryScale j)^θ ≤ entryScale j :=
    (hb ((embedTail (le_max_left k₀ (Order.succ θ))) j)).le
  exact (ciInf_le' (fun l : {k : Cardinal.{u} // θ < k ∧ k < κ} => Order.cof (DescTuple κ θ l.val)) k).trans
    (descCof_iff.mpr (desc_at_one hi))

theorem internal_cover_mono {κ p q : Cardinal.{u}} (hp : p ≤ q)
    (h : AllInternalCover κ p) : AllInternalCover κ q := by
  obtain ⟨S,hS,hCov⟩ := h
  exact ⟨S,hS.trans hp,hCov⟩

theorem eventual_power_graph_equivalence (α : Ordinal.{u}) (θ q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hPow : EventualPower (ℵ_ α) θ) :
    (AllInternalCover (ℵ_ α) q ↔ ordinaryWrhoTailMinimum (ℵ_ α) ≤ q) ∧
    (BipCover (ℵ_ α) q ↔ ordinaryWrhoTailMinimum (ℵ_ α) ≤ q) := by
  have hU := small_power_singular_upper α θ hκ hθ hθκ (by
    obtain ⟨k,hk,hb⟩ := hPow
    exact ⟨k,hk,fun i => (hb i).trans_lt i.val.value_lt⟩)
  have h1 := description_minimum_le_one hκ hθκ hPow
  have hUpper := internal_cover_mono (max_le le_rfl (h1.trans (tail_one_le hκ))) hU
  exact ⟨⟨graph_tail_lower α θ q hκ hθ hθκ,fun h => internal_cover_mono h hUpper⟩,
    ⟨bip_graph_tail_lower α θ q hκ hθ hθκ,
      fun h => all_governs_bip (internal_cover_mono h hUpper)⟩⟩

#print axioms graph_tuple_assembly
#print axioms small_power_singular_upper
#print axioms bip_graph_tail_lower
#print axioms eventual_power_graph_equivalence

abbrev AllEntry (κ k : Cardinal.{u}) := {d : DegreeCode κ // k ≤ d.value}
def allScale {κ k : Cardinal.{u}} (i : AllEntry κ k) : Cardinal.{u} := i.val.value
abbrev AllTuple (κ k : Cardinal.{u}) := Tuple (allScale (κ := κ) (k := k))

def AllTailMinimum (κ : Cardinal.{u}) : Cardinal.{u} :=
  ⨅ k : Set.Iio κ, Order.cof (AllTuple κ k.val)

theorem allTail_minimum_attained {κ : Cardinal.{u}} (hκ : 0 < κ) :
    ∃ k : Set.Iio κ, Order.cof (AllTuple κ k.val) = AllTailMinimum κ := by
  let _ : Nonempty (Set.Iio κ) := ⟨⟨0,hκ⟩⟩
  exact ciInf_mem (fun k : Set.Iio κ => Order.cof (AllTuple κ k.val))

def allTailRestrict {κ k t : Cardinal.{u}} (h : k ≤ t) (U : AllTuple κ k) :
    AllTuple κ t := fun j => U ⟨j.val,h.trans j.property⟩

def allTailExtend {κ k t : Cardinal.{u}} (U : AllTuple κ t) : AllTuple κ k :=
  fun i => if h : t ≤ i.val.value then U ⟨i.val,h⟩ else ⟨∅,⊥⟩

theorem allTail_cover_restrict {κ k t c : Cardinal.{u}} (h : k ≤ t)
    (H : CofinalAt (fun (A B : AllTuple κ k) => A ≤ B) c) :
    CofinalAt (fun (A B : AllTuple κ t) => A ≤ B) c := by
  refine cofinalAt_of_coding allTailExtend (allTailRestrict h) ?_ c H
  intro a b hab j
  let i : AllEntry κ k := ⟨j.val,h.trans j.property⟩
  have hExt : allTailExtend a i = a j := by
    unfold allTailExtend
    exact dite_eq_left j.property
  change a j ≤ b i
  exact hExt ▸ hab i

def successorAsAll {κ k : Cardinal.{u}} (j : SuccessorEntry κ k) : AllEntry κ k :=
  ⟨j.val,j.property.1⟩

def allOnlySuccessors {κ k : Cardinal.{u}} (U : AllTuple κ k) :
    OrdinaryWrhoTuple κ k := fun j => U (successorAsAll j)

def allFromSuccessors {κ k : Cardinal.{u}} (U : OrdinaryWrhoTuple κ k) : AllTuple κ k := by
  classical
  exact fun j => if h : j.val.value ∈ Set.range (Order.succ : Cardinal.{u} → Cardinal.{u}) then
    U ⟨j.val,j.property,h⟩ else ⟨∅,⊥⟩

theorem all_exceeds_successor {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    ordinaryWrhoTailMinimum κ ≤ AllTailMinimum κ := by
  obtain ⟨k,hk⟩ := allTail_minimum_attained hκ.pos
  have hC := (orderCof_le_iff_cofinalAt _).mp hk.le
  have hC' : CofinalAt (fun (A B : OrdinaryWrhoTuple κ k.val) => A ≤ B) (AllTailMinimum κ) := by
    refine cofinalAt_of_coding allFromSuccessors allOnlySuccessors ?_ _ hC
    intro a b hab j
    have he : allFromSuccessors a (successorAsAll j) = a j := by
      unfold allFromSuccessors
      exact dite_eq_left j.property.2
    change a j ≤ b (successorAsAll j)
    exact he ▸ hab (successorAsAll j)
  exact (ciInf_le' (fun l : Set.Iio κ => Order.cof (OrdinaryWrhoTuple κ l.val)) k).trans
    ((orderCof_le_iff_cofinalAt _).mpr hC')

theorem allTail_dichotomy {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    AllTailMinimum κ = 1 ∨ κ < AllTailMinimum κ := by
  classical
  by_cases h : ∃ k : Set.Iio κ, ∀ i : AllEntry κ k.val, ordinaryHostNumber (allScale i) = 1
  · obtain ⟨k,hk⟩ := h
    let U (i : AllEntry κ k.val) :=
      ((Order.cof_eq_one_iff (α := GraphCode (allScale i))).mp (hk i)).choose
    have ht : Order.cof (AllTuple κ k.val) = 1 := Order.cof_eq_one_iff.mpr
      ⟨U,fun X i => ((Order.cof_eq_one_iff (α := GraphCode (allScale i))).mp (hk i)).choose_spec (X i)⟩
    have hl := (tail_one_le hκ).trans (all_exceeds_successor hκ)
    exact Or.inl (((ciInf_le' (fun j : Set.Iio κ => Order.cof (AllTuple κ j.val)) k).trans_eq ht).antisymm hl)
  · right
    obtain ⟨k₀,hk₀⟩ := allTail_minimum_attained hκ.pos
    have hω : ℵ₀ < κ := hκ.aleph0_le.lt_of_ne
      (fun he => Cardinal.not_isSingular_aleph0 (he.symm ▸ hκ))
    let k : Set.Iio κ := ⟨max k₀.val ℵ₀,max_lt k₀.property hω⟩
    have hCover := (orderCof_le_iff_cofinalAt _).mp hk₀.le
    have hCut := allTail_cover_restrict (le_max_left k₀.val ℵ₀) hCover
    have hUpper := (orderCof_le_iff_cofinalAt _).mpr hCut
    have hk : Order.cof (AllTuple κ k.val) = AllTailMinimum κ :=
      le_antisymm hUpper (ciInf_le' (fun j : Set.Iio κ => Order.cof (AllTuple κ j.val)) k)
    rw [← hk]
    apply diagonal_product (allScale (κ := κ) (k := k.val))
      (fun i => (le_max_right k₀.val ℵ₀).trans i.property)
    intro d hd
    let t : Set.Iio κ := ⟨max k.val (Order.succ d),max_lt k.property (hκ.isSuccLimit.succ_lt hd)⟩
    have hbad : ¬ ∀ i : AllEntry κ t.val, ordinaryHostNumber (allScale i) = 1 := fun ht => h ⟨t,ht⟩
    push Not at hbad
    obtain ⟨j,hj⟩ := hbad
    let i : AllEntry κ k.val := ⟨j.val,(le_max_left _ _).trans j.property⟩
    refine ⟨i,(Order.lt_succ d).trans_le ((le_max_right _ _).trans j.property),?_⟩
    exact (one_le_ordinaryHostNumber _).lt_of_ne hj.symm

theorem all_scales_cofinal {κ k : Cardinal.{u}} (hκ : κ.IsSingular) (hk : k < κ) :
    (⨆ i : AllEntry κ k, allScale i) = κ := by
  have hB : BddAbove (Set.range (allScale (κ := κ) (k := k))) := ⟨κ,by
    rintro _ ⟨i,rfl⟩
    exact i.val.value_lt.le⟩
  exact (ciSup_le' fun i : AllEntry κ k => i.val.value_lt.le).antisymm
    ((successor_tail_iSup hκ hk).symm.trans_le
      (ciSup_le' fun j : SuccessorEntry κ k => le_ciSup hB (successorAsAll j)))

theorem all_tail_bip_lower (α : Ordinal.{u}) (θ q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (h : BipCover (ℵ_ α) q) : AllTailMinimum (ℵ_ α) ≤ q := by
  let κ := ℵ_ α
  let δ := κ.ord.cof
  let k : Set.Iio κ := ⟨Order.succ (max θ δ),hκ.isSuccLimit.succ_lt (max_lt hθκ hκ.cof_ord_lt)⟩
  let I := AllEntry κ k.val
  let b := allScale (κ := κ) (k := k.val)
  have hθb (i : I) : θ ≤ b i := (le_max_left θ δ).trans ((Order.le_succ _).trans i.property)
  have hδb (i : I) : δ ≤ b i := (le_max_right θ δ).trans ((Order.le_succ _).trans i.property)
  have hI : Cardinal.mk I ≤ θ := ((Cardinal.mk_subtype_le _).trans (mk_degreeCode_aleph_le α)).trans hθ
  have s : Scales I κ b := ⟨hκ.aleph0_le,fun i => (cof_infinite hκ).trans (hδb i),
    fun i => i.val.value_lt,fun i => hI.trans (hθb i),all_scales_cofinal hκ k.property⟩
  let _ : Nonempty I := by
    obtain ⟨i,_⟩ := exists_lt_of_lt_ciSup' (hκ.pos.trans_eq s.cofinal.symm)
    exact ⟨i⟩
  have hg := balanced_governs_high hκ (bip_cover_restrict_balanced h)
  have hc := (ciInf_le' (fun t : Set.Iio κ => Order.cof (AllTuple κ t.val)) k).trans
    (high_root_product s (cof_infinite hκ) hδb hg)
  exact absorb_root_factor hκ.aleph0_le (allTail_dichotomy hκ) (high_cover_positive hg) hc

theorem eventual_power_include_limits (α : Ordinal.{u}) (θ : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hPow : EventualPower (ℵ_ α) θ) :
    AllTailMinimum (ℵ_ α) = ordinaryWrhoTailMinimum (ℵ_ α) :=
  (all_tail_bip_lower α θ _ hκ hθ hθκ
    ((eventual_power_graph_equivalence α θ _ hκ hθ hθκ hPow).2.mpr le_rfl)).antisymm
      (all_exceeds_successor hκ)

#print axioms eventual_power_include_limits

end
end IU.Root.GlobalValency

@[expose] public section
open scoped Cardinal
namespace IU.Root.GlobalValency
open IU.ValencyUpper DegreeThreshold OneCut
open BlockIncidence.InternalSparse.ConnectedRealLower
noncomputable section

def ExceptionalMinimum (κ θ ρ : Cardinal.{u}) : Cardinal.{u} :=
  wrhoRealCoverNumber ((2 ^ θ : Cardinal.{u}).ord.ToType) ρ κ

theorem globalPositive {Z : Type u} {ρ κ q : Cardinal.{u}} (h : GlobalSubsetCover Z ρ κ q) :
    1 ≤ q := by
  obtain ⟨S,hS,hCov⟩ := h
  obtain ⟨x,hx,_⟩ := hCov ⟨∅,by simp⟩
  exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨x,hx⟩⟩)).trans hS

theorem counted_to_few_low {κ θ ρ q : Cardinal.{u}} (E : CountedCappedFamily κ q)
    (h : ∀ G : FewLowGuest κ θ ρ, E.Covers G.val.val.graph) : FewLowCover κ θ ρ q := by
  refine ⟨Set.range (Families.AsGraphs E),Cardinal.mk_range_le.trans E.count,fun G => ?_⟩
  obtain ⟨i,e,he⟩ := h G
  let g := GraphCode.normalIso (E.graph i) (E.size i)
  exact ⟨Families.AsGraphs E i,⟨i,rfl⟩,g.toEmbedding.comp e,
    fun x => (he x).trans (valency_iso g (e x)),fun h => Bool.noConfusion h⟩

theorem finite_graph_tuple_assembly (α : Ordinal.{u}) (θ k p ρ c q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθk : θ < k) (hk : k < ℵ_ α)
    (hkp : k = Order.succ p) (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = ℵ_ α)
    (hLarge : (ℵ_ α) < (2 : Cardinal.{u}) ^ θ)
    (hρ : ρ ≤ ℵ_ α)
    (hGlobal : GlobalSubsetCover ((2 ^ θ : Cardinal.{u}).ord.ToType) ρ (ℵ_ α) q)
    (hC : CofinalAt (fun (A B : OrdinaryWrhoTuple (ℵ_ α) k) => A ≤ B) c) :
    FewLowCover (ℵ_ α) θ ρ (max c q) := by
  obtain ⟨T,hT,hCov⟩ := hC
  let Z := ((2 ^ θ : Cardinal.{u}).ord.ToType)
  have perTuple (a : T) := fixed_ordinary_tuple_threshold_large_upper α θ k p ρ q hκ hθ hθk hk hkp
    hSup hLarge Z (Cardinal.mk_ord_toType _) hρ hGlobal (paddedWrhoOrdinaryGraph a.val)
  let F (a : T) := (perTuple a).choose
  let E := wrhoFusedFamilies hT F
  have hAll (G : FewLowGuest (ℵ_ α) θ ρ) : E.Covers G.val.val.graph := by
    let enum := graphEnumeration G.val.val.graph (ℵ_ α) G.val.val.cardVertsLe
    let sz (j : SuccessorEntry (ℵ_ α) k) :
        Cardinal.mk (filteredLevel enum (entryScale j)) ≤ entryScale j :=
      mk_filteredLevel_le enum (((le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ).trans
        (hθk.le.trans j.property.1))
    let X : OrdinaryWrhoTuple (ℵ_ α) k :=
      fun j => GraphCode.ofGraph (G.val.val.graph.induce (filteredLevel enum (entryScale j))) (sz j)
    obtain ⟨a,ha,hXA⟩ := hCov X
    let a' : T := ⟨a,ha⟩
    have hCoord (j : SuccessorEntry (ℵ_ α) k) :
        G.val.val.graph.induce (filteredLevel enum (entryScale j)) ↪g paddedWrhoOrdinaryGraph a j :=
      (SimpleGraph.Embedding.map (paddedWrhoOrdinaryEmbedding (a j)) (a j).graph).comp
        ((Classical.choice (hXA j)).comp (GraphCode.normalIso _ (sz j)).toEmbedding)
    exact wrhoFusedFamilies_covers hT F a' ((perTuple a').choose_spec G.val.val.verts G.val.val.graph
      G.val.val.cardVertsLe G.val.property hCoord G.property)
  by_cases hi : ℵ₀ ≤ max c q
  · have hp := (mul_le_mul' (le_max_left c q) (le_max_right c q)).trans_eq (Cardinal.mul_eq_self hi)
    exact counted_to_few_low (E.widen hp) hAll
  · have hz : Cardinal.mk E.Index ≤ ℵ_ α := E.count.trans
      ((mul_le_mul' ((le_max_left c q).trans ((le_of_not_ge hi).trans hκ.aleph0_le))
        ((le_max_right c q).trans ((le_of_not_ge hi).trans hκ.aleph0_le))).trans_eq
          (Cardinal.mul_eq_self hκ.aleph0_le))
    exact counted_to_few_low ((wrhoPoolAtOne hκ.aleph0_le E hz).widen
      ((globalPositive hGlobal).trans (le_max_right c q)))
      (fun G => wrhoPoolAtOne_covers hκ.aleph0_le E hz (hAll G))

theorem finite_ladder_power_small (α : Ordinal.{u}) (θ : Cardinal.{u})
    (_hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = ℵ_ α)
    (hSmall : (2 : Cardinal.{u}) ^ θ < ℵ_ α) :
    EventualPower (ℵ_ α) θ := by
  let K := (2 : Cardinal.{u}) ^ θ
  have hInf := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  refine ⟨K,hSmall,fun j => ?_⟩
  obtain ⟨n,hn⟩ := ladderCard_surj_interval θ (ℵ_ α) (entryScale j) hSup
    ((Cardinal.cantor θ).le.trans j.property.1) j.val.value_lt
  rw [← hn]
  change (Order.succ^[n] θ) ^ θ = Order.succ^[n] θ
  rw [finite_successor_power_eq_max θ hInf n]
  apply max_eq_left
  change K ≤ ladderCard θ n
  rw [hn]
  exact j.property.1

theorem finite_ladder_global_upper (α : Ordinal.{u}) (θ ρ q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = ℵ_ α)
    (hρ : ρ ≤ ℵ_ α)
    (hGlobal : GlobalSubsetCover ((2 ^ θ : Cardinal.{u}).ord.ToType) ρ (ℵ_ α) q) :
    FewLowCover (ℵ_ α) θ ρ (max (ordinaryWrhoTailMinimum (ℵ_ α)) q) := by
  have hInf := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  rcases ne_iff_lt_or_gt.mp (two_power_ne_finite_successor_sup θ (ℵ_ α) hInf hSup) with hSmall|hLarge
  · have hp := finite_ladder_power_small α θ hκ hθ hSup hSmall
    have hf := (eventual_power_graph_equivalence α θ _ hκ hθ hθκ hp).1.mpr
      (le_max_left (ordinaryWrhoTailMinimum (ℵ_ α)) q)
    exact cofinalAt_of_coding (fun G : FewLowGuest (ℵ_ α) θ ρ => G.val) id (fun _ _ h => h) _ hf
  · obtain ⟨kC,hC⟩ := ordinaryWrhoTailMinimum_attained (ℵ_ α) hκ.pos
    let p := max kC.val θ
    let k := Order.succ p
    have hk : k < ℵ_ α := hκ.isSuccLimit.succ_lt (max_lt kC.property hθκ)
    have hθk : θ < k := (le_max_right _ _).trans_lt (Order.lt_succ p)
    have hCover := ordinaryWrhoTail_cover_restrict ((le_max_left _ _).trans (Order.le_succ p))
      ((orderCof_le_iff_cofinalAt _).mp hC.le)
    exact finite_graph_tuple_assembly α θ k p ρ _ q hκ hθ hθk hk rfl hSup hLarge hρ hGlobal hCover

theorem finite_ladder_E_lower_bridge (α : Ordinal.{u}) (θ : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = ℵ_ α)
    (hLarge : (ℵ_ α) < (2 : Cardinal.{u}) ^ θ) :
    GlobalSubsetCover ((2 ^ θ : Cardinal.{u}).ord.ToType) (ℵ_ α) (ℵ_ α)
      (DescriptionMinimum (ℵ_ α) θ) := by
  let κ := ℵ_ α
  let Z := ((2 ^ θ : Cardinal.{u}).ord.ToType)
  have hInf := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  obtain ⟨k,hk⟩ := description_minimum_attained hκ hθκ
  let I := SuccessorEntry κ k.val
  let b := entryScale (κ := κ) (k := k.val)
  let e (i : I) : Z ≃ DescPool κ θ k.val i := by
    apply Classical.choice
    apply Cardinal.eq.mp
    rw [Cardinal.mk_ord_toType,DescPool,Cardinal.mk_ord_toType]
    obtain ⟨n,hn⟩ := ladderCard_surj_interval θ κ (b i) hSup
      (k.property.1.le.trans i.property.1) i.val.value_lt
    have hPow : (b i) ^ θ = 2 ^ θ := by
      rw [← hn]
      change (Order.succ^[n] θ) ^ θ = 2 ^ θ
      rw [finite_successor_power_eq_max θ hInf n]
      apply max_eq_right
      rw [show Order.succ^[n] θ = b i from hn]
      exact (i.val.value_lt.trans hLarge).le
    exact hPow.symm
  have hL : DescCover κ θ k.val (DescriptionMinimum κ θ) := descCof_iff.mp hk.le
  have hInd : IndependentMenuCover (fun _ : I => Z) b (DescriptionMinimum κ θ) :=
    independent_menu_cover_restrict (Function.Embedding.refl I) e (fun _ => rfl) hL
  have hI : Cardinal.mk I ≤ κ := (successorEntry_mk_le α θ k.val hθ).trans hθκ.le
  have hbs (i : I) : b i ≤ κ := i.val.value_lt.le
  exact global_cover_of_menu hκ.aleph0_le hI hbs (successor_tail_iSup hκ k.property.2) le_rfl
    ((independent_const_menu_iff hκ.aleph0_le hI hbs).mp hInd)

theorem unrestricted_from_few_low {κ θ q : Cardinal.{u}} (h : FewLowCover κ θ κ q) :
    AllInternalCover κ q :=
  cofinalAt_of_coding (fun G : CappedGraph κ =>
    (⟨G,(Cardinal.mk_subtype_le _).trans G.val.cardVertsLe⟩ : FewLowGuest κ θ κ))
      id (fun _ _ h => h) q h

theorem finite_ladder_unrestricted_upper (α : Ordinal.{u}) (θ : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = ℵ_ α) :
    AllInternalCover (ℵ_ α) (max (ordinaryWrhoTailMinimum (ℵ_ α)) (DescriptionMinimum (ℵ_ α) θ)) := by
  have hInf := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  rcases ne_iff_lt_or_gt.mp (two_power_ne_finite_successor_sup θ (ℵ_ α) hInf hSup) with hSmall|hLarge
  · exact (eventual_power_graph_equivalence α θ _ hκ hθ hθκ
      (finite_ladder_power_small α θ hκ hθ hSup hSmall)).1.mpr (le_max_left _ _)
  · exact unrestricted_from_few_low (finite_ladder_global_upper α θ _ _ hκ hθ hθκ hSup le_rfl
      (finite_ladder_E_lower_bridge α θ hκ hθ hθκ hSup hLarge))

#print axioms finite_ladder_unrestricted_upper
#print axioms finite_ladder_global_upper

abbrev WGuest (κ ρ : Cardinal.{u}) := {G : CappedGraph κ //
  Cardinal.mk (UpperWrhoExceptional G.val.graph) ≤ ρ}

def WCover (κ ρ q : Cardinal.{u}) : Prop :=
  CofinalAt (fun (G : WGuest κ ρ) (H : CappedGraph κ) => UnrootedValMode false G.val.val H.val) q

theorem equiv_global_cover {X Y : Type u} {ρ κ q : Cardinal.{u}} (e : X ≃ Y)
    (h : GlobalSubsetCover X ρ κ q) : GlobalSubsetCover Y ρ κ q := by
  refine cofinalAt_of_coding (smallPreimage e.toEmbedding) (smallImage e) ?_ q h
  intro s t hst y hy
  refine ⟨e.symm y,hst ?_,e.apply_symm_apply y⟩
  change e (e.symm y) ∈ s.val
  rw [e.apply_symm_apply]
  exact hy

theorem exceptional_readout_lower {κ ρ q : Cardinal.{u}}
    (h : GlobalSubsetCover BinaryCode.{u} ρ κ q) :
    ExceptionalMinimum κ ℵ₀ ρ ≤ q := by
  change sInf {c | GlobalSubsetCover (((2 : Cardinal.{u}) ^ ℵ₀).ord.ToType) ρ κ c} ≤ q
  apply csInf_le (s := {q | GlobalSubsetCover (((2 : Cardinal.{u}) ^ ℵ₀).ord.ToType) ρ κ q})
    (OrderBot.bddBelow _)
  exact equiv_global_cover (Classical.choice (Cardinal.eq.mp (binaryCode_card.trans
    (Cardinal.mk_ord_toType _).symm))) h

theorem rays_size_even_finite {κ ρ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hρ : ρ ≤ κ)
    (S : SmallSubset BinaryCode.{u} ρ) : Cardinal.mk (RayFamily S) ≤ κ :=
  rays_size hκ (⟨S.val,S.property.trans hρ⟩ : SmallSubset BinaryCode.{u} κ)

theorem connected_in_ray_fiber {ρ : Cardinal.{u}} (S : SmallSubset BinaryCode.{u} ρ)
    (x y : RayFamily S) (h : x.1 = y.1) : (rays S).Reachable x y := by
  rcases x with ⟨s,x⟩
  rcases y with ⟨t,y⟩
  change s = t at h
  subst t
  have hr := (ray_root_reaches x).symm.trans (ray_root_reaches y)
  exact hr.map (sigmaGraphIn (fun s : S.val => DecoratedRay.{u} s.val.down) s).toHom

def wrhoRayPacket {κ ρ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hρ : ρ ≤ κ)
    (S : SmallSubset BinaryCode.{u} ρ) : WGuest κ ρ := by
  let h := rays_size_even_finite hκ.le hρ S
  let T := GraphCode.ofGraph (rays S) h
  let e := GraphCode.normalIso (rays S) h
  have hFin (x : T.verts) : valency T.graph x < ℵ₀ :=
    (valency_iso e.symm x).trans_lt (rays_finite S (e.symm x))
  refine ⟨⟨T,fun x => (hFin x).trans hκ⟩,?_⟩
  have hAll : countableDegreeGraph T.graph = T.graph := by
    ext x y
    exact ⟨fun h => h.1,fun h => ⟨h,(hFin x).le,(hFin y).le⟩⟩
  let p (C : UpperWrhoExceptional T.graph) : T.verts := C.property.1.choose
  have hp (C : UpperWrhoExceptional T.graph) :
      C.val = {x | T.graph.Reachable (p C) x} := by
    have hh : C.val = {y | (countableDegreeGraph T.graph).Reachable (p C) y} := C.property.1.choose_spec.2
    rwa [hAll] at hh
  let F (C : UpperWrhoExceptional T.graph) : S.val := (e.symm (p C)).1
  refine (Cardinal.mk_le_of_injective (f := F) ?_).trans S.property
  intro C C' he
  apply Subtype.ext
  have hr := connected_in_ray_fiber S (e.symm (p C)) (e.symm (p C')) he
  have hr' : T.graph.Reachable (p C) (p C') := by
    simpa using hr.map e.toHom
  rw [hp C,hp C']
  ext x
  exact ⟨hr'.symm.trans,hr'.trans⟩

theorem wrho_ray_read {κ ρ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hρ : ρ ≤ κ)
    (S : SmallSubset BinaryCode.{u} ρ) (H : CappedGraph κ)
    (h : UnrootedValMode false (wrhoRayPacket hκ hρ S).val.val H.val) :
    S.val ⊆ RealizedRayCodes H.val.graph := by
  intro x hx
  obtain ⟨f,hf,_⟩ := h
  let i : S.val := ⟨x,hx⟩
  let e := GraphCode.normalIso (rays S) (rays_size_even_finite hκ.le hρ S)
  let g := sigmaGraphIn (fun s : S.val => DecoratedRay.{u} s.val.down) i
  let j := f.comp (e.toEmbedding.comp g)
  have hj : PreservesValency (DecoratedRay x.down) H.val.graph j :=
    fun y => (sigmaGraphIn_valency (fun s : S.val => DecoratedRay.{u} s.val.down) i y).trans
      ((valency_iso e (g y)).trans (hf (e (g y))))
  exact ⟨j.toHom,j.injective,hj⟩

theorem wrho_exception_lower {κ ρ q : Cardinal.{u}} (hκ : ℵ₀ < κ) (hρ : ρ ≤ κ)
    (h : WCover κ ρ q) : ExceptionalMinimum κ ℵ₀ ρ ≤ q := by
  apply exceptional_readout_lower
  refine cofinalAt_of_coding (wrhoRayPacket hκ hρ)
    (fun Y : CappedGraph κ => (⟨RealizedRayCodes Y.val.graph,
      (mk_realizedRayCodes_le _).trans Y.val.cardVertsLe⟩ : SmallSubset BinaryCode κ)) ?_ q h
  exact wrho_ray_read hκ hρ

theorem wrho_graph_lower (α : Ordinal.{u}) {θ ρ q : Cardinal.{u}}
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (h : WCover (ℵ_ α) ρ q) : ordinaryWrhoTailMinimum (ℵ_ α) ≤ q := by
  have hInf := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  apply high_graph_tail_lower α θ q hκ hθ hθκ
  refine cofinalAt_of_coding (fun G : HighGuest (ℵ_ α) θ => (⟨G.val,?_⟩ : WGuest (ℵ_ α) ρ))
    id (fun _ _ h => h) q h
  let _ : IsEmpty (LowVertices G.val.val.graph (τ := θ)) :=
    ⟨fun x => (G.property x.val).not_gt x.property⟩
  exact (exceptional_le_low G.val.val.graph hInf).trans ((Cardinal.mk_eq_zero _).trans_le zero_le)

theorem wrho_exact_all_budgets (ρ q : Cardinal.{u}) (hρ : ρ ≤ (ℵ_ (Ordinal.omega0 : Ordinal.{u}))) :
    let κ := ℵ_ (Ordinal.omega0 : Ordinal.{u})
    WCover κ ρ q ↔ max (ordinaryWrhoTailMinimum κ) (ExceptionalMinimum κ ℵ₀ ρ) ≤ q := by
  let κ := ℵ_ (Ordinal.omega0 : Ordinal.{u})
  have hκ : κ.IsSingular := Cardinal.isSingular_aleph_omega0
  have hω : ℵ₀ < κ := hκ.aleph0_le.lt_of_ne (fun h => Cardinal.not_isSingular_aleph0 (h.symm ▸ hκ))
  have hIndex : (ℵ₀ : Cardinal.{u}) + (Ordinal.omega0 : Ordinal.{u}).card ≤ ℵ₀ := by
    simp [Cardinal.add_eq_self]
  constructor
  · intro h
    exact max_le (wrho_graph_lower (Ordinal.omega0 : Ordinal.{u}) hκ hIndex hω h)
      (wrho_exception_lower hω hρ h)
  · intro h
    let Z := (((2 : Cardinal.{u}) ^ ℵ₀).ord.ToType)
    have hu := wrho_aleph_omega_internal_cover ρ Z (Cardinal.mk_ord_toType _) hρ
    obtain ⟨T,hT,hCov⟩ := hu
    refine ⟨T,hT.trans h,fun G => ?_⟩
    obtain ⟨H,hH,f,hf⟩ := hCov ⟨G.val.val,G.val.property,G.property⟩
    exact ⟨H,hH,f,hf,fun he => Bool.noConfusion he⟩

#print axioms wrho_exact_all_budgets

theorem finite_ladder_printed_upper (α : Ordinal.{u}) (θ ρ : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = ℵ_ α) (hρ : ρ ≤ ℵ_ α) :
    FewLowCover (ℵ_ α) θ ρ (max (ordinaryWrhoTailMinimum (ℵ_ α)) (ExceptionalMinimum (ℵ_ α) θ ρ)) :=
  finite_ladder_global_upper α θ ρ _ hκ hθ hθκ hSup hρ (wrhoRealCoverNumber_attained _ hρ)

theorem finite_ladder_printed_lower (α : Ordinal.{u}) (θ ρ q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (h : FewLowCover (ℵ_ α) θ ρ q) : ordinaryWrhoTailMinimum (ℵ_ α) ≤ q :=
  high_graph_tail_lower α θ q hκ hθ hθκ (few_low_implies_high h)

theorem exceptional_zero_le_one (κ θ : Cardinal.{u}) : ExceptionalMinimum κ θ 0 ≤ 1 := by
  let Z := ((2 ^ θ : Cardinal.{u}).ord.ToType)
  change sInf {c | GlobalSubsetCover Z 0 κ c} ≤ 1
  apply csInf_le (s := {c | GlobalSubsetCover Z 0 κ c}) (OrderBot.bddBelow _)
  let p : SmallSubset Z κ := ⟨∅,by simp⟩
  refine ⟨{p},(Cardinal.mk_singleton p).le,fun s => ⟨p,Set.mem_singleton _,?_⟩⟩
  have hs : s.val = ∅ := Cardinal.mk_set_eq_zero_iff.mp (s.property.antisymm zero_le)
  change s.val ⊆ p.val
  rw [hs]

theorem low_exact_omega_cover {κ ρ q : Cardinal.{u}} (hκ : ℵ₀ < κ) (hρ : ℵ₀ ≤ ρ) (hρκ : ρ ≤ κ)
    (h : FewLowCover κ ℵ₀ ρ q) : ExceptionalMinimum κ ℵ₀ ρ ≤ q := by
  have hl := few_low_E_lower hκ hρ hρκ h
  apply exceptional_readout_lower
  obtain ⟨S,hS,hCov⟩ := wrhoRealCoverNumber_attained BinaryCode.{u} hρκ
  exact ⟨S,hS.trans hl,hCov⟩

theorem fewLowCover_mono {κ θ ρ p q : Cardinal.{u}} (h : p ≤ q)
    (hp : FewLowCover κ θ ρ p) : FewLowCover κ θ ρ q := by
  obtain ⟨S,hS,hCov⟩ := hp
  exact ⟨S,hS.trans h,hCov⟩

theorem finite_ladder_printed_exact (α : Ordinal.{u}) (θ ρ q : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = ℵ_ α) (hρκ : ρ ≤ ℵ_ α)
    (hρ : ρ = 0 ∨ ℵ₀ ≤ ρ) (hExact : ρ = 0 ∨ θ = ℵ₀) :
    FewLowCover (ℵ_ α) θ ρ q ↔ max (ordinaryWrhoTailMinimum (ℵ_ α)) (ExceptionalMinimum (ℵ_ α) θ ρ) ≤ q := by
  constructor
  · intro h
    have hC := finite_ladder_printed_lower α θ ρ q hκ hθ hθκ h
    refine max_le hC ?_
    rcases hρ with rfl|hρ
    · exact (exceptional_zero_le_one (ℵ_ α) θ).trans ((tail_one_le hκ).trans hC)
    · rcases hExact with h0|rfl
      · exact (Cardinal.aleph0_pos.not_ge (h0 ▸ hρ)).elim
      · have hInf : ℵ₀ < ℵ_ α := hκ.aleph0_le.lt_of_ne
          (fun he => Cardinal.not_isSingular_aleph0 (he.symm ▸ hκ))
        exact low_exact_omega_cover hInf hρ hρκ h
  · intro h
    exact fewLowCover_mono h (finite_ladder_printed_upper α θ ρ hκ hθ hθκ hSup hρκ)

/-- The entire printed Theorem 17.3.1 (uni:val:C), expressed at every
family budget. The first bound uses the exact two tail minima. The
eventual-power equality uses arbitrary receiving hosts for bip_3.
The restricted finite ladder covers and W-rho use internal capped hosts. -/
theorem uni_val_C (α : Ordinal.{u}) (θ : Cardinal.{u})
    (hκ : (ℵ_ α).IsSingular) (hθ : ℵ₀ + α.card ≤ θ) (hθκ : θ < ℵ_ α) :
    let κ := ℵ_ α
    let C := ordinaryWrhoTailMinimum κ
    let L := DescriptionMinimum κ θ
    let ladder := (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ
    (∀ q, AllInternalCover κ q → C ≤ q) ∧
    (((∃ k < κ, ∀ j : SuccessorEntry κ k, (entryScale j) ^ θ < κ) ∨ ladder) →
      AllInternalCover κ (max C L)) ∧
    (EventualPower κ θ → ((∀ q, (AllInternalCover κ q ↔ C ≤ q) ∧ (BipCover κ q ↔ C ≤ q)) ∧
      AllTailMinimum κ = C)) ∧
    (ladder → ∀ ρ ≤ κ, (ρ = 0 ∨ ℵ₀ ≤ ρ) →
      (∀ q, FewLowCover κ θ ρ q → C ≤ q) ∧
      FewLowCover κ θ ρ (max C (ExceptionalMinimum κ θ ρ)) ∧
      ((ρ = 0 ∨ θ = ℵ₀) → ∀ q, FewLowCover κ θ ρ q ↔ max C (ExceptionalMinimum κ θ ρ) ≤ q)) ∧
    (∀ ρ ≤ ℵ_ (Ordinal.omega0 : Ordinal.{u}), ∀ q,
      WCover (ℵ_ (Ordinal.omega0 : Ordinal.{u})) ρ q ↔
      max (ordinaryWrhoTailMinimum (ℵ_ (Ordinal.omega0 : Ordinal.{u})))
        (ExceptionalMinimum (ℵ_ (Ordinal.omega0 : Ordinal.{u})) ℵ₀ ρ) ≤ q) := by
  refine ⟨fun q => graph_tail_lower α θ q hκ hθ hθκ,?_ ,?_ ,?_ ,
    fun ρ hρ q => wrho_exact_all_budgets ρ q hρ⟩
  · rintro (h|h)
    · exact small_power_singular_upper α θ hκ hθ hθκ h
    · exact finite_ladder_unrestricted_upper α θ hκ hθ hθκ h
  · intro hp
    exact ⟨fun q => eventual_power_graph_equivalence α θ q hκ hθ hθκ hp,
      eventual_power_include_limits α θ hκ hθ hθκ hp⟩
  · intro h ρ hρ hInf
    exact ⟨fun q => finite_ladder_printed_lower α θ ρ q hκ hθ hθκ,
      finite_ladder_printed_upper α θ ρ hκ hθ hθκ h hρ,
      fun he q => finite_ladder_printed_exact α θ ρ q hκ hθ hθκ h hρ hInf he⟩

#print axioms uni_val_C
end
end IU.Root.GlobalValency
