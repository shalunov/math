import PrintedReceiver
import Printed1795
import Tagged1795

/-!
# Applying the immutable §17.9.5 proof

The fixed-cardinal application uses IU179.oneGuestJump on the actual
family of hosts. The remaining inputs are the internal continuum value
and the internal face numbers from §17.9.4, in the same universe.
-/

namespace FixedCardinal
open Cardinal Topology InvariantsUniversality.FamilyLeftCompletion
universe u

variable {κ θ : Cardinal.{u}}

theorem weight_iff {X : Type u} [TopologicalSpace X] :
    WeightBound X κ ↔ IU179.WeightAtMost X κ := by
  exact ⟨fun ⟨s,h,b⟩ => ⟨s,b,h⟩,fun ⟨s,b,h⟩ => ⟨s,h,b⟩⟩

theorem receive_one_guest
    (h : ∀ (I : Type u) (H : I → Type u)
      [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)],
      #I < 2 ^ κ → (∀ i, IU179.WeightAtMost (H i) κ) →
      (∀ i, TopologicalSpace.MetrizableSpace (H i) ∨ IU179.HasInvBase (H i)) →
      IU179.OneGuest H θ) : PrintedOmission κ θ := by
  have get (I : Type u) (H : I → Type u)
      [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
      (hf : ReceiverFamily H κ) : IU179.OneGuest H θ :=
    h I H hf.1 (fun i => weight_iff.mp (hf.2 i).1) (fun i => (hf.2 i).2)
  constructor
  · intro I H _ _ _ _ hf q hq
    obtain ⟨E,g,hc,_,_,_,he,hw,ho⟩ := (get I H hf).2.1 q hq
    refine ⟨Multiplicative E, inferInstance, inferInstance, inferInstance, hc,
      weight_iff.mpr hw, ?_, fun i f hh => ho i ⟨f,hh⟩⟩
    intro x
    exact congrArg Multiplicative.ofAdd (he x.toAdd)
  · intro I H _ _ _ _ hf p hp
    obtain ⟨E,g,s,hc,_,_,hd,_,hl,_,ho⟩ := (get I H hf).2.2 p hp
    refine ⟨E,g,s,hc,hd,?_,fun i f hh => ho i ⟨f,hh⟩⟩
    simpa only [ClarksonHost.RealClarkson, one_div] using hl

theorem negative_from_faces (hc : fixedK.{u} = 𝔠)
    (faces : IU179.FaceNumbers fixedK.{u} fixedTheta) :
    Negative fixedK.{u} ∧ ExactLists fixedK.{u} := by
  apply from_printed_omission
  apply receive_one_guest
  intro I H _ _ _ _
  exact IU179.oneGuestJump H hc faces

theorem negative_from_face_lower (hc : κ = 𝔠) (hθ : θ ≤ κ)
    (faces : IU179.FaceLower κ θ) : Negative κ ∧ ExactLists κ := by
  have hk : ℵ₀ ≤ κ := hc.symm ▸ aleph0_le_continuum
  have om : PrintedOmission κ θ := by
    apply receive_one_guest
    intro I H _ _ _ _
    exact IU179.oneGuestOmitted H hc (faces.infiniteBound hc) faces
  have he := exact_lists hk hθ om.project
  exact ⟨none_universal hk he,he⟩

theorem negative_from_tagged {R : Type u} (hc : fixedK.{u} = 𝔠) (hr : #R = fixedK)
    (faces : IU179.TaggedOmission fixedK fixedTheta R) :
    Negative fixedK.{u} ∧ ExactLists fixedK.{u} :=
  negative_from_face_lower hc theta_lt.le (faces.lower hr)

end FixedCardinal
