import FaceColumns1794

/-! Applications of the face construction. At the GCH starting point,
the checked ordinal used for the size bound remains a cardinal. This
uses only the public chain condition and graph preservation lemmas. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794
open Cardinal Order IU1631 IU1632 IU1637Cohen EastonBV EastonBV.Name EastonGround
open scoped Ordinal
universe u

/-- Protect the size bound even when it is below the density of Add(ω,κ).
For each possible shorter domain use a regular successor above its size. -/
theorem cohen_bound_preserved (κ : Cardinal.{u}) {θ : Cardinal.{u}} (hθ : ℵ₀ < θ) :
    (cardinalCollapseTruth θ : CohenAlgebra κ) = ⊥ := by
  let A : Name (CohenAlgebra κ) := check (ordPreset θ.ord)
  have h : ∀ x y, beq x y ⊓ Power.onto A x ≤ Power.onto A y :=
    by
      intro x y
      unfold Power.onto
      rw [inf_iSup_eq]
      exact iSup_mono fun G => le_inf
        ((inf_le_inf_left _ inf_le_left).trans (functionalGraph_domain_congr A G x y))
        ((inf_le_inf_left _ inf_le_right).trans (coversGraph_domain_congr A G x y))
  change allNameSome (check (ordPreset θ.ord)) (Power.onto A) = ⊥
  rw [allNameSome_checkOrdinal _ _ h]
  refine iSup_eq_bot.mpr fun i => ?_
  let d := i.toOrd.val
  let ν := max ℵ₀ #d.ToType
  have hν : ℵ₀ ≤ ν := le_max_left _ _
  have hreg := isRegular_succ hν
  have hlt : #d.ToType < succ ν := (le_max_right _ _).trans_lt (lt_succ _)
  have he : (succ ν).ord ≤ θ.ord :=
    ord_le_ord.mpr (succ_le_of_lt (max_lt hθ ((mk_toType d).trans_lt (lt_ord.mp i.toOrd.property))))
  have cc : DeltaCount.ChainCondition (succ ℵ₀)
      (@SparseNames.Compatible (AddPoset ℵ₀ κ) _) :=
    chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le
  have hp := Protects.of_cc hreg hlt (SparseNames.cc_mono cc (succ_le_succ hν))
  let _ := Cardinal.noMaxOrder hreg.aleph0_le
  change Power.onto A (check (ordPreset d)) = ⊥
  refine iSup_eq_bot.mpr fun G => bot_unique ?_
  apply le_trans _ (hp.actualCofinalGraph (d := d) le_rfl
    (Classical.choice (stage_nonempty_of_regular hreg)) G).le
  exact inf_le_inf (bankFunctionTruth_mono_codomain (checkedOrdinal_sub_of_le he))
    (coverage_forces_cofinalCheckedOrdinal he G)

theorem gch_extension (hGCH : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = succ a) :
    let κ : Cardinal.{u} := ℵ_ ω₁
    Power.Exact (CohenAlgebra κ) ℵ₀ κ ∧
    (cardinalCollapseTruth (ℵ_ ω) : CohenAlgebra κ) = ⊥ ∧
    AllFaces (CohenAlgebra κ) κ (ℵ_ ω) := by
  obtain ⟨hk,hs,hc,hθ⟩ := gch_axes hGCH
  exact ⟨cohen_real_count hs hc,
    cohen_bound_preserved _ (aleph0_lt_aleph.mpr Ordinal.omega0_pos),
    hθ ▸ cohen_extension hk hs hc⟩

/-- Combined application on the public carriers. This asserts no result
about the decoder spectrum or any other universality number of §16.4.5. -/
theorem face_applications :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = succ a) →
      AllFaces (CohenAlgebra (ℵ_ ω₁ : Cardinal.{u})) (ℵ_ ω₁) (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B],
        #(Index B (Color κ)) = κ → Power.Exact B ℵ₀ κ → AllFaces B κ (theta κ.ord.cof)) ∧
      (Power.Exact (CohenAlgebra κ) ℵ₀ κ ∧
        AllFaces (CohenAlgebra κ) κ (theta κ.ord.cof))) := by
  refine ⟨fun hg => (gch_extension hg).2.2,fun κ hk hs hc => ?_⟩
  exact ⟨fun _ _ => general_extension hk hs hc,cohen_real_count hs hc,cohen_extension hk hs hc⟩

end IU1794
end
#print axioms IU1794.cohen_bound_preserved
#print axioms IU1794.gch_extension
#print axioms IU1794.face_applications
