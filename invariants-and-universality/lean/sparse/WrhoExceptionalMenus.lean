module
public import WrhoProfileRecursion

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

/-- This is definitionally the Wρ exceptional-component predicate used in
the checked lower bound. Store component sets, not distinguished points. -/
def UpperWrhoExceptional {V : Type u} (G : SimpleGraph V) : Set (Set V) :=
  {C | (∃ x, valency G x ≤ ℵ₀ ∧ C = {y | (countableDegreeGraph G).Reachable x y}) ∧
    {y | y ∈ C ∧ valency G y < ℵ₀}.Infinite}

section Requests
variable {N V I Z : Type u} {κ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ ℵ₀) {G : SimpleGraph V} (e : G ↪g D.graph)

abbrev WEligible := {x : V // D.g (e x) ≤ (bottomRank D).value}
abbrev WBaseComponent := Set.range (fun x : WEligible D e =>
  rankComponent D e (bottomRank D) x.val)

def wrhoComponent (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) : WBaseComponent D e :=
  ⟨rankComponent D e (bottomRank D) x,⟨⟨x,hx⟩,rfl⟩⟩

def wrhoRep (C : WBaseComponent D e) : WEligible D e := Classical.choose C.property

theorem wrhoRep_component (C : WBaseComponent D e) :
    rankComponent D e (bottomRank D) (wrhoRep D e C).val = C.val :=
  Classical.choose_spec C.property

theorem wrhoRep_entry (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) :
    D.entry (e (wrhoRep D e (wrhoComponent D e x hx)).val) = D.entry (e x) := by
  apply rankComponent_entry D e (bottomRank D) x hx
  change _ ∈ (wrhoComponent D e x hx).val
  rw [← wrhoRep_component D e]
  exact rankComponent_root D e _ _

def wrhoFiniteVertices (C : Set V) : Set V := {y | y ∈ C ∧ valency G y < ℵ₀}

abbrev WExceptionalComponent := {C : WBaseComponent D e // (wrhoFiniteVertices C.val (G := G)).Infinite}

variable (hLabel : ∀ y, D.label (e y) = valency G y) (hEdge : GuestEdgeGuard D e)

include hLabel hEdge in
theorem mk_wExceptional_le :
    Cardinal.mk (WExceptionalComponent D e) ≤ Cardinal.mk (UpperWrhoExceptional G) := by
  let f (C : WExceptionalComponent D e) : UpperWrhoExceptional G := by
    let x := wrhoRep D e C.val
    have hx : valency G x.val ≤ ℵ₀ := calc
      _ = D.label (e x.val) := (hLabel x.val).symm
      _ ≤ D.g (e x.val) := le_max_right _ _
      _ ≤ (bottomRank D).value := x.property
      _ = ℵ₀ := bottomRank_value D
    refine ⟨C.val.val,⟨x.val,hx,?_⟩,C.property⟩
    exact (wrhoRep_component D e C.val).symm.trans
      (countableDegree_component_eq D e hLabel hEdge x.val).symm
  exact Cardinal.mk_le_of_injective (f := f) (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : UpperWrhoExceptional G => z.val) h)))

variable (i : N → I) (b : I → Cardinal.{u}) (he : ∀ z, D.entry z = b (i z))

def wrhoRepIndex (C : WBaseComponent D e) : I := i (e (wrhoRep D e C).val)

def wrhoExactAt (C : WBaseComponent D e) : ExactBottomPool D (b (wrhoRepIndex D e i C)) :=
  requestedBottomAt D i b he e le_rfl hLabel hEdge
    (wrhoRepIndex D e i C) ⟨(wrhoRep D e C).val,rfl,(wrhoRep D e C).property⟩

variable (enc : ∀ j, ExactBottomPool D (b j) ↪ Z)

def wrhoExceptionalCode (C : WExceptionalComponent D e) : Z :=
  enc (wrhoRepIndex D e i C.val) (wrhoExactAt D e hLabel hEdge i b he C.val)

def wrhoRequestedMenu
    (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j) : SmallMenu Z I b :=
  fun j => by
    let U := {C : WExceptionalComponent D e // wrhoRepIndex D e i C.val = j}
    let f (C : U) : {x : V // i (e x) = j} :=
      ⟨(wrhoRep D e C.val.val).val,C.property⟩
    have hf : Function.Injective f := by
      intro a c h
      have hx : (wrhoRep D e a.val.val).val = (wrhoRep D e c.val.val).val :=
        congrArg (fun z : {x : V // i (e x) = j} => z.val) h
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      rw [← wrhoRep_component D e a.val.val,← wrhoRep_component D e c.val.val,hx]
    exact ⟨Set.range (fun C : U => wrhoExceptionalCode D e hLabel hEdge i b he enc C.val),
      Cardinal.mk_range_le.trans ((Cardinal.mk_le_of_injective hf).trans (hGuest j))⟩

theorem wrhoRequestedMenu_union_le {ρ : Cardinal.{u}}
    (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j)
    (hExcept : Cardinal.mk (UpperWrhoExceptional G) ≤ ρ) :
    Cardinal.mk (wrhoRequestedMenu D e hLabel hEdge i b he enc hGuest).Union ≤ ρ := by
  have hSub : (wrhoRequestedMenu D e hLabel hEdge i b he enc hGuest).Union ⊆
      Set.range (wrhoExceptionalCode D e hLabel hEdge i b he enc) := by
    intro z hz
    obtain ⟨j,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨C,hC⟩ := hz
    exact ⟨C.val,hC⟩
  exact (Cardinal.mk_subtype_le_of_subset hSub).trans
    (Cardinal.mk_range_le.trans ((mk_wExceptional_le D e hLabel hEdge).trans hExcept))

structure WrhoBagWorks (C : Set V)
    (s : SmallSubset (D.Token (bottomRank D)) (bottomRank D).value) : Prop where
  shell : ∀ y ∈ C ∪ boundary (G := G) C, D.nameToken (bottomRank D) (e y) ∈ s.val
  exactStar : ∀ y ∈ C, valency G y < ℵ₀ → ∀ z, D.graph.Adj (e y) z →
    (D.nameToken (bottomRank D) z ∈ s.val ↔ z ∈ e '' G.neighborSet y)

theorem actualBottomRequest_works (x : V) (hx : D.g (e x) ≤ (bottomRank D).value) :
    WrhoBagWorks D e (rankComponent D e (bottomRank D) x)
      (actualBottomRequest D e le_rfl hLabel hEdge x hx).val := by
  have hSet : (actualBottomRequest D e le_rfl hLabel hEdge x hx).val.val =
      (fun y => D.nameToken (bottomRank D) (e y)) ''
        (rankComponent D e (bottomRank D) x ∪ boundary (G := G) (rankComponent D e (bottomRank D) x)) := by
    have hr : (bottomRank D).value < D.entry (e x) := (bottomRank_value D).symm ▸ D.theta_lt_entry (e x)
    change exactRequestedTokens D e (bottomRank D) (bottomPast D e) _
      (fun z hz => hr.trans_le (rankComponent_entry D e _ x hx z hz).symm.le) = _
    rw [bottom_requested_past_irrelevant]
  refine ⟨fun y hy => by rw [hSet]; exact ⟨y,hy,rfl⟩,?_⟩
  intro y hy _ z hz
  rw [hSet]
  constructor
  · rintro ⟨v,_,h⟩
    have hh := D.nameToken_injective _ h
    exact ⟨v,e.map_adj_iff.mp (hh.symm ▸ hz),hh⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,Or.inr (Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hv⟩),rfl⟩

structure WrhoRepairBank (a : Cardinal.{u}) where
  bags : CountedBags (D.Token (bottomRank D)) (bottomRank D).value a
  legal : ∀ s ∈ bags.bank, s ∈ ExactBottomPool D a
  covers : ∀ (W : Type u) (H : SimpleGraph W) (f : H ↪g D.graph)
      (_hLabel : ∀ y, D.label (f y) = valency H y) (_hEdge : GuestEdgeGuard D f)
      (x : W) (_hx : D.g (f x) ≤ (bottomRank D).value)
      (_hb : D.entry (f x) = a)
      (_hFin : (wrhoFiniteVertices (rankComponent D f (bottomRank D) x) (G := H)).Finite),
      ∃ s ∈ bags.bank, WrhoBagWorks D f (rankComponent D f (bottomRank D) x) s

def wrhoRepairBank (a : Cardinal.{u}) (ha : ℵ₀ ≤ a) (hak : a < κ)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard ℵ₀ j.down) = κ)
    (hN : Cardinal.mk (visibleNames D a) ≤ a) : WrhoRepairBank D a := by
  let H := finite_ladder_repaired_bottom_catalogue D a ha hak hSup hN
  refine ⟨H.choose,H.choose_spec.1,?_⟩
  intro W G f hL hE x hx hEq hFin
  obtain ⟨s,hs,hSh,hSt⟩ := H.choose_spec.2 W G f hL hE x hx hEq hFin
  exact ⟨s,hs,⟨hSh,hSt⟩⟩

def wrhoRepairExactSet {a : Cardinal.{u}} (R : WrhoRepairBank D a) : Set (ExactBottomPool D a) :=
  {s | s.val ∈ R.bags.bank}

theorem mk_wrhoRepairExactSet_le {a : Cardinal.{u}} (R : WrhoRepairBank D a) :
    Cardinal.mk (wrhoRepairExactSet D R) ≤ a := by
  let f (s : wrhoRepairExactSet D R) : R.bags.bank := ⟨s.val.val,s.property⟩
  exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : R.bags.bank => z.val) h)))).trans R.bags.count

def wrhoAugmentedMenu (R : ∀ j, WrhoRepairBank D (b j))
    (hb : ∀ j, ℵ₀ ≤ b j) (A : SmallMenu Z I b) :
    IndependentMenu (fun j => ExactBottomPool D (b j)) b :=
  fun j => ⟨(smallPreimage (enc j) (A j)).val ∪ wrhoRepairExactSet D (R j),
    ((Cardinal.mk_union_le _ _).trans
      (add_le_add (smallPreimage (enc j) (A j)).property (mk_wrhoRepairExactSet_le D (R j)))).trans_eq
      (Cardinal.add_eq_self (hb j))⟩


theorem wrho_cast_bottom_val {a c : Cardinal.{u}} (h : a = c) (x : ExactBottomPool D a) :
    (cast (congrArg (fun t : Cardinal.{u} => (ExactBottomPool D t : Type u)) h) x).val = x.val := by
  subst c
  rfl

theorem wrhoExactAt_works (C : WBaseComponent D e) :
    WrhoBagWorks D e C.val (wrhoExactAt D e hLabel hEdge i b he C).val := by
  let x := wrhoRep D e C
  have hE : D.entry (e x.val) = b (wrhoRepIndex D e i C) := he (e x.val)
  change WrhoBagWorks D e C.val
    (cast (congrArg (fun t : Cardinal.{u} => (ExactBottomPool D t : Type u)) hE)
      (actualBottomRequest D e le_rfl hLabel hEdge x.val x.property)).val
  rw [wrho_cast_bottom_val D hE,← wrhoRep_component D e C]
  exact actualBottomRequest_works D e hLabel hEdge _ _

variable (R : ∀ j, WrhoRepairBank D (b j)) (hb : ∀ j, ℵ₀ ≤ b j) (A : SmallMenu Z I b)
variable (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j)
variable (hA : (wrhoRequestedMenu D e hLabel hEdge i b he enc hGuest).Covers A)

include hLabel hEdge he hGuest hA in
theorem wrhoSelected_exists (C : WBaseComponent D e) :
    ∃ s ∈ (wrhoAugmentedMenu D b enc R hb A (wrhoRepIndex D e i C)).val,
      WrhoBagWorks D e C.val s.val := by
  classical
  let j := wrhoRepIndex D e i C
  by_cases hInf : (wrhoFiniteVertices C.val (G := G)).Infinite
  · let w := wrhoExactAt D e hLabel hEdge i b he C
    let C' : WExceptionalComponent D e := ⟨C,hInf⟩
    refine ⟨w,Or.inl (hA j ?_),wrhoExactAt_works D e hLabel hEdge i b he C⟩
    exact ⟨⟨C',rfl⟩,rfl⟩
  · let x := wrhoRep D e C
    have hx : D.entry (e x.val) = b j := he (e x.val)
    have hFin : (wrhoFiniteVertices (rankComponent D e (bottomRank D) x.val) (G := G)).Finite := by
      rw [wrhoRep_component D e C]
      exact Set.not_infinite.mp hInf
    obtain ⟨s,hs,hWork⟩ := (R j).covers V G e hLabel hEdge x.val x.property hx hFin
    let t : ExactBottomPool D (b j) := ⟨s,(R j).legal s hs⟩
    refine ⟨t,Or.inr hs,?_⟩
    rw [← wrhoRep_component D e C]
    exact hWork

include he hLabel hEdge hGuest hA in
def wrhoPlanOfMenu (hbκ : ∀ j, b j < κ)
    (hN : ∀ j, Cardinal.mk {z : N | D.entry z ≤ b j} ≤ b j)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard ℵ₀ j.down) = κ)
    (hUnique : Function.Injective b) :
    WrhoBottomPlan D e
      (indexedFiniteBanks D i b (wrhoAugmentedMenu D b enc R hb A) he le_rfl hb hbκ hN hSup) := by
  let T := wrhoAugmentedMenu D b enc R hb A
  let B := indexedFiniteBanks D i b T he le_rfl hb hbκ hN hSup
  let p := wrhoSelected_exists D e hLabel hEdge i b he enc R hb A hGuest hA
  refine ⟨fun x hx => (p (wrhoComponent D e x hx)).choose.val,?_,?_,?_,?_⟩
  · intro x hx
    let C := wrhoComponent D e x hx
    let j := wrhoRepIndex D e i C
    let t := (p C).choose
    have ht : t ∈ (T j).val := (p C).choose_spec.1
    have hE : b j = D.entry (e x) :=
      (he (e (wrhoRep D e C).val)).symm.trans (wrhoRep_entry D e x hx)
    let s : ExactBottomPool D (D.entry (e x)) :=
      cast (congrArg (fun a : Cardinal.{u} => (ExactBottomPool D a : Type u)) hE) t
    have hS : s ∈ (B.menu (occupiedEntry D (e x))).val := by
      apply (indexedBottomChoice_mem D i b T he hUnique (occupiedEntry D (e x)) j hE s).mpr
      have hCast {a c : Cardinal.{u}} (h : a = c) (t : ExactBottomPool D a) :
          cast (congrArg (fun m : Cardinal.{u} => (ExactBottomPool D m : Type u)) h.symm)
            (cast (congrArg (fun m : Cardinal.{u} => (ExactBottomPool D m : Type u)) h) t) = t := by
        subst c
        rfl
      exact (hCast hE t).symm ▸ ht
    change t.val ∈ ((B.atEntry (occupiedEntry D (e x))).atRank (bottomRank D)).bank
    rw [(B.atEntry (occupiedEntry D (e x))).bottom_bank]
    exact ⟨s,hS,wrho_cast_bottom_val D hE t⟩
  · intro x hx y hy hc
    have hEq : wrhoComponent D e x hx = wrhoComponent D e y hy := Subtype.ext hc
    exact congrArg (fun C => (p C).choose.val) hEq
  · intro x hx y hy
    exact (p (wrhoComponent D e x hx)).choose_spec.2.shell y hy
  · intro x hx hFin z hAdj hz
    exact ((p (wrhoComponent D e x hx)).choose_spec.2.exactStar x
      (rankComponent_root D e _ x) hFin z hAdj).mp hz

#print axioms wrhoPlanOfMenu

#print axioms wrhoRequestedMenu_union_le
#print axioms wrhoRepairBank

end Requests

section Counted

variable {N I Z : Type u} {κ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ ℵ₀) (i : N → I) (b : I → Cardinal.{u})
variable (he : ∀ z, D.entry z = b (i z))
variable (enc : ∀ j, ExactBottomPool D (b j) ↪ Z)

include he enc in
/-- The actual ambient host count with repaired components, under the
union-sized E budget (including zero and positive finite budgets). -/
theorem wrho_large_finite_bottom_bank (ρ q : Cardinal.{u})
    (hI : Cardinal.mk I ≤ ℵ₀) (hUnique : Function.Injective b)
    (hb : ∀ j, ℵ₀ ≤ b j) (hbκ : ∀ j, b j < κ)
    (hN : ∀ j, Cardinal.mk {z : N | D.entry z ≤ b j} ≤ b j)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard ℵ₀ j.down) = κ)
    (hBottomMenu : SmallMenuCover Z I b ρ q) :
    ∃ E : CountedCappedFamily κ q,
      ∀ (W : Type u) (H : SimpleGraph W) (f : H ↪g D.graph)
        (_hLabel : ∀ x, D.label (f x) = valency H x) (_hEdge : GuestEdgeGuard D f)
        (_hGuest : ∀ j, Cardinal.mk {x : W // i (f x) = j} ≤ b j)
        (_hExcept : Cardinal.mk (UpperWrhoExceptional H) ≤ ρ), E.Covers H := by
  obtain ⟨T,hT,hCov⟩ := hBottomMenu
  let R (j : I) := wrhoRepairBank D (b j) (hb j) (hbκ j) hSup (hN j)
  let B (A : T) := indexedFiniteBanks D i b (wrhoAugmentedMenu D b enc R hb A.val)
    he le_rfl hb hbκ hN hSup
  let keep (A : T) : Set D.RawCopies := {z | FiniteAdmitted D (B A) z}
  have hCopies (A : T) (j : I) : Cardinal.mk {z : keep A // i z.val.1 = j} ≤ b j := by
    let f (z : {z : keep A // i z.val.1 = j}) : FiniteEntryCopies D (B A) i j :=
      ⟨z.val.val,z.property,z.val.property⟩
    have hf : Function.Injective f := by
      intro x y h
      exact Subtype.ext (Subtype.ext
        (congrArg (fun z : FiniteEntryCopies D (B A) i j => z.val) h))
    exact (Cardinal.mk_le_of_injective hf).trans
      (mk_finiteEntryCopies_le D (B A) i b he hN hb hSup j)
  have hPrefix (A : T) (r : Cardinal.{u}) (hr : ℵ₀ ≤ r) :
      Cardinal.mk {z : keep A // D.entry z.val.1 ≤ r} ≤ r :=
    D.retained_prefix_of_per_entry (keep A) i b he le_rfl hI (hCopies A) hr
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
  refine ⟨E,fun W H f hLabel hEdge hGuest hExcept => ?_⟩
  let req := wrhoRequestedMenu D f hLabel hEdge i b he enc hGuest
  have hReq : Cardinal.mk req.Union ≤ ρ :=
    wrhoRequestedMenu_union_le D f hLabel hEdge i b he enc hGuest hExcept
  obtain ⟨A,ha,hA⟩ := hCov ⟨req,hReq⟩
  let a : T := ⟨A,ha⟩
  let plan := wrhoPlanOfMenu D f hLabel hEdge i b he enc R hb A hGuest hA hbκ hN hSup hUnique
  let F := wrhoGuestProfiles D f (B a) plan hLabel hEdge (keep a)
    (fun x => wrhoGuestRaw_mem D f (B a) plan hLabel hEdge x)
  exact ⟨a,F.embed D,F.embed_preserves_valency D (fun r hr _ => hPrefix a r hr) hLabel⟩

end Counted

#print axioms wrho_large_finite_bottom_bank

/-- Fixed ordinary tuple on the large-continuum branch, with the precise
Wρ restriction for every cardinal ρ, including zero and finite. -/
theorem fixed_ordinary_tuple_wrho_large_upper
    (α : Ordinal.{u}) (k p ρ q : Cardinal.{u}) (hκ : (ℵ_ α).IsSingular)
    (hθ : ℵ₀ + α.card ≤ ℵ₀) (hθk : ℵ₀ < k) (hk : k < ℵ_ α) (hkp : k = Order.succ p)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard ℵ₀ i.down) = ℵ_ α)
    (hLarge : ℵ_ α < (2 : Cardinal.{u}) ^ ℵ₀)
    (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀)
    (hρ : ρ ≤ ℵ_ α) (hGlobal : GlobalSubsetCover Z ρ (ℵ_ α) q)
    (U : ∀ i : SuccessorEntry (ℵ_ α) k, SimpleGraph (entryScale i).ord.ToType) :
    ∃ E : CountedCappedFamily (ℵ_ α) q,
      ∀ (V : Type u) (G : SimpleGraph V) (hV : Cardinal.mk V ≤ ℵ_ α)
        (_hd : ∀ x, valency G x < ℵ_ α)
        (_coord : ∀ i, G.induce (filteredLevel (graphEnumeration G (ℵ_ α) hV) (entryScale i)) ↪g U i)
        (_hExcept : Cardinal.mk (UpperWrhoExceptional G) ≤ ρ), E.Covers G := by
  have hω : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ := le_rfl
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
  have hI := successorEntry_mk_le α ℵ₀ k hθ
  have hθb (j : S) : ℵ₀ ≤ b j := hθk.le.trans j.property.1
  have hbκ (j : S) : b j < ℵ_ α := j.val.value_lt
  have hN (j : S) : Cardinal.mk {z : selectedNames P A | D.entry z ≤ b j} ≤ b j :=
    mk_selected_through_le P A (hω.trans (hθb j)) (hI.trans (hθb j))
  have hBottom (j : S) : Cardinal.mk (ExactBottomPool D (b j)) ≤ (2 : Cardinal.{u}) ^ ℵ₀ :=
    finiteLadder_bottom_pool_le D (b j) hω (hN j) ((hbκ j).trans hLarge).le
  let enc (j : S) : ExactBottomPool D (b j) ↪ Z :=
    Classical.choice ((Cardinal.le_def _ _).mp ((hBottom j).trans_eq hZ.symm))
  have hMenu : SmallMenuCover Z S b ρ q :=
    (finite_successor_reals_menu_equality ℵ₀ (ℵ_ α) ρ q Z S b hω hZ hρ hI
      hθb (fun j => (hbκ j).le) hSup (successor_tail_iSup hκ hk)
      (fun h => (h.not_ge hLarge.le).elim)).mpr hGlobal
  obtain ⟨E,hAll⟩ := wrho_large_finite_bottom_bank D i b he enc ρ q
    hI entryScale_injective hθb hbκ hN hSup hMenu
  refine ⟨E,fun V G hV hd coord hExcept => ?_⟩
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
  exact hAll V G f hLabel hEdge hGuest hExcept


#print axioms fixed_ordinary_tuple_wrho_large_upper


end
end IU.ValencyUpper
