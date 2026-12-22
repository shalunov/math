module

public import GuestSharedProfiles

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

variable {κ θ k : Cardinal.{u}} {V : Type u}
variable (P : AddressPools (entryScale (κ := κ) (k := k)))
variable (U : ∀ i : SuccessorEntry κ k, SimpleGraph (entryScale i).ord.ToType)
variable (A : NameMenu P κ)
variable (hθ : ℵ₀ ≤ θ) (hθk : θ < k) (hk : k < κ)
variable {G : SimpleGraph V} (F : ReadbackInput G κ entryScale U)
variable (hA : ∀ i, (F.requiredNames i).val ⊆ (A i).val)

def firstThinnedGuestCopy (x : V) : (firstThinnedLabels P U A hθk hk).RawCopies :=
  guestRaw (firstThinnedLabels P U A hθk hk)
    (F.embedInSelected entryScale_injective A hA) hθ
    (F.embedInSelected_label entryScale_injective A hA) x

/-- How the checked first bank becomes an actual capped host. One second
bank with room for the selected guest profiles suffices. The bank has at
most b raw copies at entry b; size≤κ, strict ambient degree cap, inducedness,
and equality of actual degrees on the image all follow. A small cofinal
family of such second banks is a separate cardinal theorem. -/
theorem shared_component_lift_selected
    (hI : Cardinal.mk (SuccessorEntry κ k) ≤ θ)
    (keep : Set (firstThinnedLabels P U A hθk hk).RawCopies)
    (hKeep : ∀ i : SuccessorEntry κ k, Cardinal.mk {z : keep // z.val.1.val.1 = i} ≤ entryScale i)
    (hContains : ∀ x, firstThinnedGuestCopy P U A hθ hθk hk F hA x ∈ keep) :
    let D := firstThinnedLabels P U A hθk hk
    Cardinal.mk (D.CappedCopies keep) ≤ κ ∧
      (∀ x, valency (D.cappedCopyGraph keep) x < κ) ∧
      ∃ f : G ↪g D.cappedCopyGraph keep,
        PreservesValency G (D.cappedCopyGraph keep) f := by
  let D := firstThinnedLabels P U A hθk hk
  let e : G ↪g D.graph := F.embedInSelected entryScale_injective A hA
  have hLabel : ∀ x, D.label (e x) = valency G x :=
    F.embedInSelected_label entryScale_injective A hA
  have hPrefix (r : Cardinal.{u}) (hr : θ ≤ r) :
      Cardinal.mk {z : keep // D.entry z.val.1 ≤ r} ≤ r :=
    D.retained_prefix_of_per_entry keep (fun x => x.val.1) entryScale (fun _ => rfl) hθ hI hKeep hr
  have hWhole : Cardinal.mk keep ≤ κ := by
    let f (z : keep) : {z : keep // D.entry z.val.1 ≤ κ} :=
      ⟨z,(D.entry_lt_cap z.val.1).le⟩
    exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ h => congrArg Subtype.val h)).trans
      (hPrefix κ D.theta_lt_cap.le)
  have hCross {x y : V} (hxy : G.Adj x y) :
      D.CrossCap (guestRaw D e hθ hLabel x) (guestRaw D e hθ hLabel y) :=
    firstThinned_crossCap P U A hθk hk (e.map_adj_iff.mpr hxy)
  let B := exactGuestProfiles D e hθ hLabel keep hContains (fun hxy => hCross hxy)
  refine ⟨D.mk_cappedCopy_le hWhole, D.cappedCopy_strict (fun r hr _ => hPrefix r hr),
    B.embed D, B.embed_preserves_valency D (fun r hr _ => hPrefix r hr) hLabel⟩

end

#print axioms shared_component_lift_selected

end IU.ValencyUpper

