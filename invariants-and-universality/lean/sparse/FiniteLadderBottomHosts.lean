module

public import FiniteAdmittedProfiles

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section
variable {N I V : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) (i : N → I) (b : I → Cardinal.{u})
variable (he : ∀ z, D.entry z = b (i z))
variable {G : SimpleGraph V} (e : G ↪g D.graph)
variable (hθ : ℵ₀ ≤ θ) (hLabel : ∀ y, D.label (e y) = valency G y) (hEdge : GuestEdgeGuard D e)

def requestedBottomAt (j : I)
    (x : {x : V // i (e x) = j ∧ D.g (e x) ≤ (bottomRank D).value}) :
    ExactBottomPool D (b j) :=
  cast (congrArg (fun a : Cardinal.{u} => (ExactBottomPool D a : Type u))
    ((he (e x.val)).trans (congrArg b x.property.1)))
    (actualBottomRequest D e hθ hLabel hEdge x.val x.property.2)

def requestedBottomMenu (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j) :
    IndependentMenu (fun j => ExactBottomPool D (b j)) b :=
  fun j => ⟨Set.range (requestedBottomAt D i b he e hθ hLabel hEdge j),
    Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le_of_subset
      (p := fun x => i (e x) = j ∧ D.g (e x) ≤ (bottomRank D).value)
      (q := fun x => i (e x) = j) (fun _ hx => hx.1)).trans (hGuest j))⟩

/-- The actual exact bottom menu request implied by one guest. All higher
choices are irrelevant to the request. -/
theorem fitted_to_indexed_bottom (hUnique : Function.Injective b)
    (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j)
    (A : IndependentMenu (fun j => ExactBottomPool D (b j)) b)
    (hθb : ∀ j, θ ≤ b j) (hbκ : ∀ j, b j < κ)
    (hN : ∀ j, Cardinal.mk {z : N | D.entry z ≤ b j} ≤ b j)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard θ j.down) = κ)
    (hA : ∀ j, ((requestedBottomMenu D i b he e hθ hLabel hEdge hGuest) j).val ⊆ (A j).val) :
    GuestBottomFits D e (indexedFiniteBanks D i b A he hθ hθb hbκ hN hSup) hθ hLabel hEdge := by
  intro x hx
  have hm := hA (i (e x)) ⟨⟨x,rfl,hx⟩,rfl⟩
  exact (indexedBottomChoice_mem D i b A he hUnique (occupiedEntry D (e x))
    (i (e x)) (he (e x)).symm (actualBottomRequest D e hθ hLabel hEdge x hx)).mpr hm

include he in
/-- In the large-continuum finite-ladder case, one selected bottom menu
gives a host with every admitted list retained; there is genuinely no
second thinning or multiplication by another E budget. -/
theorem large_finite_bottom_bank (q : Cardinal.{u})
    (hθ' : ℵ₀ ≤ θ) (hI : Cardinal.mk I ≤ θ) (hUnique : Function.Injective b)
    (hθb : ∀ j, θ ≤ b j) (hbκ : ∀ j, b j < κ)
    (hN : ∀ j, Cardinal.mk {z : N | D.entry z ≤ b j} ≤ b j)
    (hSup : (⨆ j : ULift.{u} ℕ, ladderCard θ j.down) = κ)
    (hBottomMenu : IndependentMenuCover (fun j => ExactBottomPool D (b j)) b q) :
    ∃ E : CountedCappedFamily κ q,
      ∀ (W : Type u) (H : SimpleGraph W) (f : H ↪g D.graph)
        (_hLabel : ∀ x, D.label (f x) = valency H x)
        (_hEdge : GuestEdgeGuard D f)
        (_hGuest : ∀ j, Cardinal.mk {x : W // i (f x) = j} ≤ b j),
        E.Covers H := by
  obtain ⟨T,hT,hCov⟩ := hBottomMenu
  let B (A : T) := indexedFiniteBanks D i b A.val he hθ' hθb hbκ hN hSup
  let keep (A : T) : Set D.RawCopies := {z | FiniteAdmitted D (B A) z}
  have hCopies (A : T) (j : I) : Cardinal.mk {z : keep A // i z.val.1 = j} ≤ b j := by
    let f (z : {z : keep A // i z.val.1 = j}) : FiniteEntryCopies D (B A) i j :=
      ⟨z.val.val,z.property,z.val.property⟩
    have hf : Function.Injective f := by
      intro x y h
      exact Subtype.ext (Subtype.ext
        (congrArg (fun z : FiniteEntryCopies D (B A) i j => z.val) h))
    exact (Cardinal.mk_le_of_injective hf).trans
      (mk_finiteEntryCopies_le D (B A) i b he hN (fun j => hθ'.trans (hθb j)) hSup j)
  have hPrefix (A : T) (r : Cardinal.{u}) (hr : θ ≤ r) :
      Cardinal.mk {z : keep A // D.entry z.val.1 ≤ r} ≤ r :=
    D.retained_prefix_of_per_entry (keep A) i b he hθ' hI (hCopies A) hr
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
  refine ⟨E,fun W H f hLabel hEdge hGuest => ?_⟩
  obtain ⟨A,ha,hA⟩ := hCov (requestedBottomMenu D i b he f hθ' hLabel hEdge hGuest)
  let a : T := ⟨A,ha⟩
  have hFit := fitted_to_indexed_bottom D i b he f hθ' hLabel hEdge
    hUnique hGuest A hθb hbκ hN hSup hA
  let F := menuGuestProfiles D f (B a) hθ' hLabel hEdge hFit (keep a)
    (fun x r hLo hHi => menuGuestRaw_inBank D f (B a) hθ' hLabel hEdge hFit x r hLo hHi)
  exact ⟨a,F.embed D,F.embed_preserves_valency D (fun r hr _ => hPrefix a r hr) hLabel⟩

end
#print axioms large_finite_bottom_bank
end IU.ValencyUpper

