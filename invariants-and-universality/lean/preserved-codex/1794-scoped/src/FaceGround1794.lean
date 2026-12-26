import FaceInduction1794

/-! Apply §16.4.1 to the constructed ground domains and identify the
minimum on the same System used in §16.3.1. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal IU1631 InvariantsUniversality.MissingColors
universe u
variable {I : Type u} {X : I → Type u} {κ q : Cardinal.{u}}

theorem value_of_exact [Nonempty I]
    (h : ExactDecoderNumber (k := κ) (dropFace X) q) :
    (faceSystem X).v κ = ↑q := by
  classical
  obtain ⟨⟨J,D,he,hD⟩,hl⟩ := h
  have hu := IU1631.System.reindex ((cover_iff X D).mpr hD) he
  let C := {μ : Cardinal.{u} | (faceSystem X).ground κ μ.ord}
  have hn : C.Nonempty := ⟨q,hu⟩
  have hm : sInf C = q := by
    apply le_antisymm (csInf_le' (s := C) hu)
    apply le_csInf hn
    rintro μ ⟨F,hF⟩
    have hc := (cover_iff X (κ := κ) (fun j => F j PUnit.unit)).mp
      (by intro a; obtain ⟨j,f,hf⟩ := hF a; refine ⟨j,f,?_⟩
          rintro ⟨⟨⟩,x⟩; exact hf ⟨PUnit.unit,x⟩)
    exact (hl _ _ hc).trans_eq (mk_ord_toType μ)
  unfold IU1631.System.v IU1631.System.number
  rw [dite_eq_left (show ∃ μ : Cardinal.{u}, (faceSystem X).ground κ μ.ord from ⟨q,hu⟩)]
  exact congrArg (fun a : Cardinal.{u} => (a : WithTop Cardinal.{u})) hm

theorem omitted_table (h : ExactDecoderNumber (k := κ) (dropFace X) q)
    {J R : Type u} (e : Color κ ≃ R) (D : J → (I → Color κ) → R) (hj : #J < q) :
    ∃ A : Tuple X → R, ∀ j, ¬ ReadsFaces X κ (D j) A := by
  classical
  by_contra! hn
  apply hj.not_ge
  apply h.2 J (fun j x => e.symm (D j x))
  intro A
  obtain ⟨j,f,hf⟩ := hn (e ∘ A)
  refine ⟨j,reads_iff.mp ⟨f,fun x => ?_⟩⟩
  exact (congrArg e.symm (hf x)).trans (e.symm_apply_apply _)

structure Ground (X : I → Type u) [Nontrivial I] (κ θ : Cardinal.{u}) : Prop where
  axes : ∀ i, #(X i) < θ
  tuples : #(Tuple X) < θ
  separated : JointlySeparate (dropFace X)
  obstruction : ∃ w : Tuple X → Rank κ, ¬ ProjectionBounded (dropFace X) w
  exactNumber : ExactDecoderNumber (k := κ) (dropFace X) (2 ^ κ)
  value : (faceSystem X).v κ = ↑(2 ^ κ : Cardinal.{u})

theorem ground_faces (hk : κ.IsSingular) (hS : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u),
      Fintype.card I = n ∧ Ground X κ (theta κ.ord.cof) := by
  obtain ⟨I,hI,X,w,hcard,hx,hs,hw⟩ := obstruction hc n (Nat.le_trans (by decide) hn)
  have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hn)
  have he := hs.le.trans (theta_lt hk hS hc).le
  have hu : UsedProjectionsAtMost (dropFace X) κ :=
    fun _ => Cardinal.mk_range_le.trans he
  have h := missing_colors_exact_at_strong_limit hk hS (joint X) hu hw he
  exact ⟨I,hI,hnt,X,hcard,hx,hs,joint X,⟨w,hw⟩,h,value_of_exact h⟩

end IU1794
end
#print axioms IU1794.value_of_exact
#print axioms IU1794.omitted_table
#print axioms IU1794.ground_faces
