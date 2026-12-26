import IU211Actions

open Set Filter MeasureTheory
open InvariantsUniversality.RowPermutation (C Ω μ Window)

namespace InvariantsUniversality

theorem haar_whole_field_pair_921
    (A : RowCore.Family)
    (K : C → Set (ℕ → ℕ))
    (P : Ω → Set (ℕ → ℕ))
    (hreg : RowCore.Regular (ae μ) A)
    (hcap : RowCore.Capture (ae μ) A)
    (hdec : ∀ᵐ x ∂μ, P x = ⋃ v ∈ A x, K v)
    (hF : ∀ x y : Ω,
      (∃ F : Window, ∀ i ∉ F, {j : ℕ | x i j ≠ y i j}.Finite) →
      P x = P y) :
    ∃ T : Set (Ω × Ω),
      MeasurableSet T ∧
      (μ.prod μ) Tᶜ = 0 ∧
      (∀ p ∈ T, P p.2 = P p.1) ∧
      (∀ s : Ω → (ℕ → ℕ), Measurable s →
        (∀ z : Ω, s z ∈ P z) →
        ∀ p ∈ T, s p.2 ∈ P p.1) := by
  -- Use the order of the arguments in mix_mp. Outside F the second array is unchanged.
  have splice (F : Window) (x z : Ω) : P (RowCore.mix F x z) = P z := by
    refine hF _ _ ⟨F, ?_⟩
    intro i hi
    simp [RowCore.mix, hi]
  -- Intersect over windows before choosing a label or an element of its decoded set.
  have windows : ∀ᵐ p ∂μ.prod μ, ∀ F : Window,
      ∀ v ∈ RowCore.sectionList (ae μ) A F p.1, K v ⊆ P p.2 := by
    apply eventually_countable_forall.mpr
    intro F
    have hm := (RowCore.mix_mp F).quasiMeasurePreserving
    filter_upwards [hm.ae (RowCore.sec_le RowCore.prob_theory hreg F), hm.ae hdec]
      with p hs hd v hv y hy
    rw [RowCore.sec_mix (Subset.rfl : (F : Set ℕ) ⊆ F)] at hs
    rw [← splice F p.1 p.2, hd]
    exact mem_iUnion₂.mpr ⟨v, hs hv, hy⟩
  have forward : ∀ᵐ p ∂μ.prod μ, P p.1 ⊆ P p.2 := by
    filter_upwards [windows, Measure.quasiMeasurePreserving_fst.ae hcap,
      Measure.quasiMeasurePreserving_fst.ae hdec] with p hw hc hd y hy
    rw [hd] at hy
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp hy
    obtain ⟨F, hsec⟩ := hc v hv
    exact hw F v hsec hyv
  have reverse : ∀ᵐ p ∂μ.prod μ, P p.2 ⊆ P p.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae forward
  have pair : ∀ᵐ p ∂μ.prod μ, P p.2 = P p.1 := by
    filter_upwards [reverse, forward] with p h₁ h₂
    exact Subset.antisymm h₁ h₂
  -- Cover the exceptional pairs without assuming the equality locus is measurable.
  obtain ⟨N, hsub, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp pair)
  have good : ∀ p ∈ Nᶜ, P p.2 = P p.1 := by
    intro p hp
    by_contra h
    exact hp (hsub h)
  refine ⟨Nᶜ, hm.compl, by rwa [compl_compl], good, ?_⟩
  intro s _ hs p hp
  rw [← good p hp]
  exact hs p.2

end InvariantsUniversality
