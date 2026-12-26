import OneGuest1795
import FaceBound

/-! Direct adapter for §17.9.4 stated using IU1794.ReadsFaces and an
arbitrary presentation R of the continuum in the working universe. -/
namespace IU179
universe u
open Cardinal TopologicalSpace IU1631

variable {κ θ : Cardinal.{u}} {R : Type u}

def TaggedOmission (κ θ : Cardinal.{u}) (R : Type u) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (S : Type u) (X : S → Type u),
    #S = n ∧ (∀ i, #(X i) ≤ θ) ∧
    ∀ (J : Type u), #J < 2 ^ κ → ∀ D : J → (S → Color κ) → R,
      ∃ A : IU1794.Tuple X → R, ∀ j, ¬ IU1794.ReadsFaces X κ (D j) A

theorem TaggedOmission.lower (h : TaggedOmission κ θ R) (hr : #R = κ) :
    FaceLower κ θ := by
  obtain ⟨c⟩ : Nonempty (R ≃ Color κ) := Cardinal.eq.mp (hr.trans (mk_ord_toType _).symm)
  intro n hn
  obtain ⟨S,X,hS,hX,om⟩ := h n hn
  refine ⟨S,X,hS,hX,?_⟩
  intro J D hD
  apply le_of_not_gt
  intro hJ
  obtain ⟨A,hA⟩ := om J hJ (fun j a => c.symm (D j a))
  obtain ⟨j,hj⟩ := hD (fun x => c (A x))
  obtain ⟨f,hf⟩ := IU1794.reads_iff.mpr hj
  exact hA j ⟨f,fun x => c.symm_apply_eq.mpr (hf x)⟩

theorem oneGuestOfTaggedOmission (hc : κ = 𝔠)
    (hr : #R = κ) (faces : TaggedOmission κ θ R)
    {I : Type u} (H : I → Type u) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    (hI : #I < 2 ^ κ) (hW : ∀ i, WeightAtMost (H i) κ)
    (hH : ∀ i, MetrizableSpace (H i) ∨ HasInvBase (H i)) : OneGuest H θ :=
  oneGuestOmitted H hc ((faces.lower hr).infiniteBound hc) (faces.lower hr) hI hW hH

end IU179

#print axioms IU179.TaggedOmission.lower
#print axioms IU179.oneGuestOfTaggedOmission
