import FaceGround1794
import FaceRecode1794
import FaceSizes1794

/-! Real-valued missing tables on every arity n ≥ 2 in the extension.
The size of a family is tested by a covering graph on the actual name.
The upper bound includes a single name witnessing total coverage. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ q θ : Cardinal.{u}}
  {S : IU1631.System.{u}} {X : I → Type u}

/-- Subsets of the checked ω, including the new reals. -/
abbrev Cantor (B : Type u) [CompleteBooleanAlgebra B] := Power.name B ℵ₀

def outputAtLength (S : IU1631.System.{u}) (κ : Cardinal.{u}) (R J : Name B) : B :=
  ⨆ τ : Ordinal.{u}, beq J (check (ordPreset τ)) ⊓ outputTruth S κ R τ

def familyNumber (S : IU1631.System.{u}) (κ : Cardinal.{u}) (R : Name B)
    (p : B) : WithTop Cardinal.{u} :=
  IU1631.System.number (fun τ => p ≤ outputFamilyTruth S κ R τ.card)

structure ExactReal (S : IU1631.System.{u}) (B : Type u) [CompleteBooleanAlgebra B]
    (κ q : Cardinal.{u}) : Prop where
  upper : ∃ L : Name B, outputCovers S κ (Cantor B) q.ord L = ⊤
  lower : ∀ τ : Ordinal.{u}, τ < q.ord → outputTruth S κ (Cantor B) τ = ⊥
  sets : outputFamilyTruth S κ (Cantor B) q = ⊤ ∧
    ∀ μ : Cardinal.{u}, μ < q → outputFamilyTruth S κ (Cantor B) μ = ⊥
  shorter : allNameSome (check (ordPreset q.ord)) (outputAtLength S κ (Cantor B)) = ⊥
  least : ∀ p : B, ⊥ < p →
    outputNumber S κ (Cantor B) p = ↑q ∧ familyNumber S κ (Cantor B) p = ↑q

theorem exact_real (hk : ℵ₀ ≤ κ) (ht : IU1631.Result B κ) (hc : Power.Exact B ℵ₀ κ)
    (hv : S.v κ = ↑q) : ExactReal S B κ q := by
  have h := ht.systems S
  obtain ⟨e⟩ := hc.enumeration
  have eq (τ : Ordinal.{u}) : outputTruth S κ (Cantor B) τ = S.listTruth B κ τ :=
    real_truth hk hc S τ
  have fam (μ : Cardinal.{u}) : outputFamilyTruth S κ (Cantor B) μ = S.familyTruth B κ μ := by
    rw [output_family_eq_list _ _ ((Alphabet.reals e).typed (zeroColor hk)), eq, h.sets]
  have len : outputAtLength S κ (Cantor B) = S.atLength κ := by
    funext J
    unfold outputAtLength IU1631.System.atLength
    simp only [eq]
  obtain ⟨_,_,hmin,hfamily,hshort⟩ := h.attained q hv
  refine ⟨?_,fun τ hτ => (eq τ).trans (hshort τ hτ),
    ⟨(fam q).trans hfamily,fun μ hμ => (fam μ).trans ((h.sets μ).trans
      (hshort _ (ord_lt_ord.mpr hμ)))⟩,?_,?_⟩
  · obtain ⟨L,hL⟩ := h.ascend _ (IU1631.System.v_spec hv).1
    exact ⟨_,top_unique ((Alphabet.ordinals B κ).changeList_covers
      (Alphabet.reals e) (zeroColor hk) (S := S) (τ := q.ord) (L := L) hL.ge)⟩
  · rw [len]
    exact compl_eq_top.mp (top_unique (hmin.ge.trans inf_le_right))
  · intro p hp
    obtain ⟨hl,hs⟩ := h.equality p hp
    unfold outputNumber familyNumber
    simp only [fam,eq]
    exact ⟨hl.trans hv,hs.trans hv⟩

/-- The same ground axes work in all eligible extensions. -/
structure FaceResult (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u})
    {I : Type u} [Nontrivial I] (X : I → Type u) : Prop where
  ground : Ground X κ θ
  sizes : FaceSizes B κ θ X
  power : Power.Exact B κ (2 ^ κ)
  reals : ExactReal (faceSystem X) B κ (2 ^ κ)

def AllFaces (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) : Prop :=
  θ < κ ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u),
      Fintype.card I = n ∧ FaceResult B κ θ X

theorem extend_ground [Finite I] [Nontrivial I] (hk : ℵ₀ ≤ κ)
    (ht : IU1631.Result B κ) (hc : Power.Exact B ℵ₀ κ)
    (hθ : ℵ₀ ≤ θ) (hθκ : θ < κ) (hg : Ground X κ θ) : FaceResult B κ θ X :=
  ⟨hg,faceSizes ht hθ hθκ (fun i => (hg.axes i).le),Power.exact hk ht,
    exact_real hk ht hc hg.value⟩

theorem from_transfer (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (ht : IU1631.Result B κ) (hr : Power.Exact B ℵ₀ κ) :
    AllFaces B κ (theta κ.ord.cof) := by
  have hθκ := theta_lt hk hs hc
  refine ⟨hθκ,fun n hn => ?_⟩
  obtain ⟨I,hI,htI,X,hnI,hg⟩ := ground_faces hk hs hc n hn
  exact ⟨I,hI,htI,X,hnI,extend_ground hk.aleph0_le ht hr (hc.le.trans (mu_le_theta _)) hθκ hg⟩

theorem general_extension (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (hp : #(Index B (Color κ)) = κ) (hr : Power.Exact B ℵ₀ κ) :
    AllFaces B κ (theta κ.ord.cof) :=
  from_transfer hk hs hc (((IU1631.exactTransfer κ hk.aleph0_le).1 B).2.1 hp) hr

end IU1794
end
#print axioms IU1794.exact_real
#print axioms IU1794.extend_ground
#print axioms IU1794.general_extension
