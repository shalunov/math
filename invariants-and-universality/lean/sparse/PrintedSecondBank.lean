module

public import SecondBankBudget

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

structure CountedCappedFamily (κ q : Cardinal.{u}) where
  Index : Type u
  count : Cardinal.mk Index ≤ q
  Carrier : Index → Type u
  graph : ∀ j, SimpleGraph (Carrier j)
  size : ∀ j, Cardinal.mk (Carrier j) ≤ κ
  degree : ∀ j (x : Carrier j), valency (graph j) x < κ

def CountedCappedFamily.Covers {κ q : Cardinal.{u}} (H : CountedCappedFamily κ q)
    {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ j, ∃ e : G ↪g H.graph j, PreservesValency G (H.graph j) e

variable (α : Ordinal.{u}) (θ k : Cardinal.{u})
variable (P : AddressPools (entryScale (κ := ℵ_ α) (k := k)))
variable (U : ∀ i : SuccessorEntry (ℵ_ α) k, SimpleGraph (entryScale i).ord.ToType)
variable (A : NameMenu P (ℵ_ α))

theorem successorEntry_mk_le (h : ℵ₀ + α.card ≤ θ) :
    Cardinal.mk (SuccessorEntry (ℵ_ α) k) ≤ θ :=
  ((Cardinal.mk_subtype_le _).trans (mk_degreeCode_aleph_le α)).trans h

theorem descriptionPower_fixed (b : Cardinal.{u}) (hθ : ℵ₀ ≤ θ) :
    (b ^ θ) ^ θ = b ^ θ := by
  rw [← Cardinal.power_mul,Cardinal.mul_eq_self hθ]

/-- The general exact-bottom section of the printed cardinal proof:
m_b=b^θ<κ on the chosen tail, with no regularity/strong-limit replacement. -/
def firstThinnedEntryBanks
    (hθ : ℵ₀ + α.card ≤ θ) (hθk : θ < k) (hk : k < ℵ_ α)
    (hSmall : ∀ j : SuccessorEntry (ℵ_ α) k, (entryScale j) ^ θ < ℵ_ α) :
    EntryBanks (firstThinnedLabels P U A hθk hk) (fun b => b ^ θ) := by
  let D := firstThinnedLabels P U A hθk hk
  have hω : ℵ₀ ≤ θ := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  have hα : α.card ≤ θ := (le_add_self : α.card ≤ ℵ₀ + α.card).trans hθ
  have hR : Cardinal.mk (DegreeCode (ℵ_ α)) ≤ θ := (mk_degreeCode_aleph_le α).trans hθ
  have hI := successorEntry_mk_le α θ k hθ
  intro a
  let x : selectedNames P A := Classical.choose a.property
  have ha : D.entry x = a.val := Classical.choose_spec a.property
  have hθa : θ ≤ a.val := (D.theta_lt_entry x).le.trans ha.le
  have hωa : ℵ₀ ≤ a.val := hω.trans hθa
  have hA : a.val ≤ a.val ^ θ := Cardinal.self_le_power _ (Cardinal.one_le_aleph0.trans hω)
  have hM : ℵ₀ ≤ a.val ^ θ := hωa.trans hA
  have hL : a.val ^ θ < ℵ_ α := ha ▸ hSmall x.val.1
  have hCount : Cardinal.mk {z : selectedNames P A | D.entry z ≤ a.val} ≤ a.val ^ θ :=
    (mk_selected_through_le P A hωa (hI.trans hθa)).trans hA
  exact buildEntryCatalogue D a.val (a.val ^ θ) hM hCount hR
    (descriptionPower_fixed θ a.val hω)
    (local_covers_below_aleph α θ _ hω hα hM hL (descriptionPower_fixed θ a.val hω))

/-- For the fixed first-thinned name graph, the printed product budget
of the actual b^θ pools pays for the exact valency-preserving second
lift, on the tail where b^θ<κ. No catalogue or profile-size assumption
is inserted in the conclusion. -/
theorem second_bank_printed_small_powers
    (q : Cardinal.{u}) (hθ : ℵ₀ + α.card ≤ θ) (hθk : θ < k) (hk : k < ℵ_ α)
    (hSmall : ∀ j : SuccessorEntry (ℵ_ α) k, (entryScale j) ^ θ < ℵ_ α)
    (hBudget : IndependentMenuCover
      (fun j : SuccessorEntry (ℵ_ α) k => ((entryScale j) ^ θ).ord.ToType) entryScale q) :
    ∃ E : CountedCappedFamily (ℵ_ α) q,
      ∀ (V : Type u) (G : SimpleGraph V) (F : ReadbackInput G (ℵ_ α) entryScale U)
        (_hA : ∀ i, (F.requiredNames i).val ⊆ (A i).val),
        E.Covers G := by
  classical
  let D := firstThinnedLabels P U A hθk hk
  let m (b : Cardinal.{u}) := b ^ θ
  let B := firstThinnedEntryBanks α θ k P U A hθ hθk hk hSmall
  let i (z : selectedNames P A) := z.val.1
  have he (x : selectedNames P A) : D.entry x = entryScale (i x) := rfl
  have hω : ℵ₀ ≤ θ := (le_self_add : (ℵ₀ : Cardinal.{u}) ≤ ℵ₀ + α.card).trans hθ
  have hI := successorEntry_mk_le α θ k hθ
  have hRank := (mk_degreeCode_aleph_le α).trans hθ
  have hBM (j : SuccessorEntry (ℵ_ α) k) : entryScale j ≤ m (entryScale j) :=
    Cardinal.self_le_power _ (Cardinal.one_le_aleph0.trans hω)
  have hN (j : SuccessorEntry (ℵ_ α) k) :
      Cardinal.mk {x : selectedNames P A | D.entry x ≤ entryScale j} ≤ m (entryScale j) :=
    (mk_selected_through_le P A (hω.trans (hθk.le.trans j.property.1))
      (hI.trans (hθk.le.trans j.property.1))).trans (hBM j)
  have hM (j : SuccessorEntry (ℵ_ α) k) : ℵ₀ ≤ m (entryScale j) :=
    (hω.trans (hθk.le.trans j.property.1)).trans (hBM j)
  have hCards := mk_entryCopies_le D m B i entryScale he hN hM hRank
    (fun j => descriptionPower_fixed θ (entryScale j) hω)
  have hCov : IndependentMenuCover (fun j => EntryCopies D m B i j) entryScale q :=
    independent_menu_cover_of_card_le (fun j => (hCards j).trans_eq
      (Cardinal.mk_ord_toType (m (entryScale j))).symm) hBudget
  obtain ⟨T,hT,hHost,hAll⟩ := catalogue_second_bank D m B i entryScale q hω hI he hCov
  let keep (a : T) := retainedBy D m B i entryScale a.val
  let E : CountedCappedFamily (ℵ_ α) q := {
    Index := T
    count := hT
    Carrier := fun a => D.CappedCopies (keep a)
    graph := fun a => D.cappedCopyGraph (keep a)
    size := fun a => (hHost a.val a.property).1
    degree := fun a => (hHost a.val a.property).2 }
  refine ⟨E,fun V G F hA => ?_⟩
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
  have hGuest (j : SuccessorEntry (ℵ_ α) k) : Cardinal.mk {x : V // i (f x) = j} ≤ entryScale j := by
    let g (x : {x : V // i (f x) = j}) : F.layer j :=
      ⟨x.val,F.layer_mono ((congrArg entryScale x.property).le) (F.entry_mem x.val)⟩
    exact (Cardinal.mk_le_of_injective (f := g) (fun _ _ h =>
      Subtype.ext (congrArg (fun x : F.layer j => x.val) h))).trans (F.layer_size j)
  obtain ⟨a,ha,g,hg⟩ := hAll V G f hLabel hEdge hGuest
  exact ⟨⟨a,ha⟩,g,hg⟩

end

#print axioms firstThinnedEntryBanks
#print axioms second_bank_printed_small_powers
end IU.ValencyUpper

