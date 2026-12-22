module

public import CountedCompleteProfiles

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {N I : Type u} {κ θ : Cardinal.{u}}
variable (D : LabeledNameGraph N κ θ) (m : Cardinal.{u} → Cardinal.{u}) (B : EntryBanks D m)
variable (i : N → I) (b : I → Cardinal.{u})

abbrev RetentionMenu :=
  IndependentMenu (fun j => EntryCopies D m B i j) b

/-- A second menu genuinely selects only ≤b complete copies at entry b. -/
def retainedBy (A : RetentionMenu D m B i b) : Set D.RawCopies :=
  {z | ∃ h : Admitted D m B z, (⟨z,rfl,h⟩ : EntryCopies D m B i (i z.1)) ∈ (A (i z.1)).val}

theorem retainedBy_entry_card (A : RetentionMenu D m B i b) (j : I) :
    Cardinal.mk {z : retainedBy D m B i b A // i z.val.1 = j} ≤ b j := by
  classical
  let f (z : {z : retainedBy D m B i b A // i z.val.1 = j}) : (A j).val := by
    let h : Admitted D m B z.val.val := Classical.choose z.val.property
    have hMem := Classical.choose_spec z.val.property
    have aux (a : I) (hx : i z.val.val.1 = a) :
        (⟨z.val.val,hx,h⟩ : EntryCopies D m B i a) ∈ (A a).val := by
      subst a
      exact hMem
    exact ⟨⟨z.val.val,z.property,h⟩,aux j z.property⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : (A j).val => z.val.val) h))
  exact (Cardinal.mk_le_of_injective hf).trans (A j).property

theorem retainedBy_prefix_card (A : RetentionMenu D m B i b) (hθ : ℵ₀ ≤ θ)
    (hI : Cardinal.mk I ≤ θ) (he : ∀ x, D.entry x = b (i x)) {r : Cardinal.{u}} (hr : θ ≤ r) :
    Cardinal.mk {z : retainedBy D m B i b A // D.entry z.val.1 ≤ r} ≤ r :=
  D.retained_prefix_of_per_entry _ i b he hθ hI (retainedBy_entry_card D m B i b A) hr

theorem retainedBy_card (A : RetentionMenu D m B i b) (hθ : ℵ₀ ≤ θ)
    (hI : Cardinal.mk I ≤ θ) (he : ∀ x, D.entry x = b (i x)) :
    Cardinal.mk (retainedBy D m B i b A) ≤ κ := by
  let f (z : retainedBy D m B i b A) :
      {z : retainedBy D m B i b A // D.entry z.val.1 ≤ κ} := ⟨z,(D.entry_lt_cap z.val.1).le⟩
  exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ h => congrArg (fun z :
    {z : retainedBy D m B i b A // D.entry z.val.1 ≤ κ} => z.val) h)).trans
    (retainedBy_prefix_card D m B i b A hθ hI he D.theta_lt_cap.le)

variable {V : Type u} {G : SimpleGraph V} (e : G ↪g D.graph)
variable (hθ : ℵ₀ ≤ θ) (hLabel : ∀ x, D.label (e x) = valency G x) (hEdge : GuestEdgeGuard D e)

theorem certifiedGuestAdmitted (x : V) :
    Admitted D m B (certifiedGuestRaw D e m B hθ hLabel hEdge x) :=
  fun r hg he => certifiedGuestRaw_inBank D e m B hθ hLabel hEdge x r hg he

def requestedCopy (j : I) (x : {x : V // i (e x) = j}) :
    EntryCopies D m B i j :=
  ⟨certifiedGuestRaw D e m B hθ hLabel hEdge x.val,x.property,
    certifiedGuestAdmitted D m B e hθ hLabel hEdge x.val⟩

/-- Each guest asks for ≤b copies in one entry even though there are m_b
available copies across all guests. -/
def requestedMenu (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j) :
    RetentionMenu D m B i b :=
  fun j => ⟨Set.range (requestedCopy D m B i e hθ hLabel hEdge j),Cardinal.mk_range_le.trans (hGuest j)⟩

theorem certified_raw_retained (hGuest : ∀ j, Cardinal.mk {x : V // i (e x) = j} ≤ b j)
    (A : RetentionMenu D m B i b)
    (hA : ∀ j, ((requestedMenu D m B i b e hθ hLabel hEdge hGuest) j).val ⊆ (A j).val)
    (x : V) :
    certifiedGuestRaw D e m B hθ hLabel hEdge x ∈ retainedBy D m B i b A := by
  exact ⟨certifiedGuestAdmitted D m B e hθ hLabel hEdge x,
    hA (i (e x)) ⟨⟨x,rfl⟩,rfl⟩⟩

/-- The derived second retention budget on a fixed thin graph. The
catalogue is fixed before the guest; exact capped hosts are then selected
once from the coordinatewise retention cover. -/
theorem catalogue_second_bank (q : Cardinal.{u})
    (hθ' : ℵ₀ ≤ θ) (hI : Cardinal.mk I ≤ θ) (he : ∀ x, D.entry x = b (i x))
    (hBank : IndependentMenuCover (fun j => EntryCopies D m B i j) b q) :
    ∃ T : Set (RetentionMenu D m B i b), Cardinal.mk T ≤ q ∧
      (∀ A ∈ T, Cardinal.mk (D.CappedCopies (retainedBy D m B i b A)) ≤ κ ∧
        ∀ x, valency (D.cappedCopyGraph (retainedBy D m B i b A)) x < κ) ∧
      ∀ (W : Type u) (H : SimpleGraph W) (f : H ↪g D.graph)
        (_hLabel : ∀ x, D.label (f x) = valency H x)
        (_hEdge : GuestEdgeGuard D f)
        (_hGuest : ∀ j, Cardinal.mk {x : W // i (f x) = j} ≤ b j),
        ∃ A ∈ T, ∃ E : H ↪g D.cappedCopyGraph (retainedBy D m B i b A),
          PreservesValency H (D.cappedCopyGraph (retainedBy D m B i b A)) E := by
  obtain ⟨T,hT,hCov⟩ := hBank
  refine ⟨T,hT,?_,fun W H f hLabel hEdge hGuest => ?_⟩
  · intro A _
    exact ⟨D.mk_cappedCopy_le (retainedBy_card D m B i b A hθ' hI he),
      D.cappedCopy_strict (fun r hr _ => retainedBy_prefix_card D m B i b A hθ' hI he hr)⟩
  · obtain ⟨A,hA,h⟩ := hCov (requestedMenu D m B i b f hθ' hLabel hEdge hGuest)
    let F := certifiedGuestProfiles D f m B hθ' hLabel hEdge (retainedBy D m B i b A)
      (certified_raw_retained D m B i b f hθ' hLabel hEdge hGuest A h)
    exact ⟨A,hA,F.embed D,F.embed_preserves_valency D
      (fun r hr _ => retainedBy_prefix_card D m B i b A hθ' hI he hr) hLabel⟩

end
#print axioms catalogue_second_bank
end IU.ValencyUpper

