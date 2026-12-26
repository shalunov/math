import IU211Actions

open Set Filter
open InvariantsUniversality
open InvariantsUniversality.RowPermutation

/-- A captured label carries the entire fixed set `K v` across a finite splice.
The resulting residual set of pairs works simultaneously for all selectors. -/
theorem category_whole_component_splice
    (P : Ω → Set (ℕ → ℕ))
    (A : RowCore.Family)
    (K : C → Set (ℕ → ℕ))
    (reg : RowCore.Regular (residual Ω) A)
    (cap : RowCore.Capture (residual Ω) A)
    (components : ∀ᶠ z in residual Ω, ∀ y : ℕ → ℕ,
      y ∈ P z ↔ ∃ v ∈ A z, y ∈ K v)
    (inv : ∀ x z : Ω,
      {i : ℕ | {j : ℕ | x i j ≠ z i j}.Infinite}.Finite →
      P x = P z)
    (ne : ∀ x, (P x).Nonempty) :
    (∃ G : Set (Ω × Ω), MeasurableSet G ∧
      G ∈ residual (Ω × Ω) ∧
      ∀ p ∈ G, P p.2 = P p.1) ∧
    (∀ s : Ω → (ℕ → ℕ), Measurable s →
      (∀ z, s z ∈ P z) →
      ∀ᶠ p in residual (Ω × Ω), s p.2 ∈ P p.1) ∧
    (∃ y : ℕ → ℕ, ∀ᶠ x in residual Ω, y ∈ P x) := by
  let := RowCore.res_ne
  -- Only the field needs to be invariant under replacing finitely many rows.
  have same (F : Window) (z x : Ω) : P (RowCore.mix F z x) = P x := by
    apply inv
    apply F.finite_toSet.subset
    intro i hi
    by_contra h
    change i ∉ F at h
    exact hi (by simp [RowCore.mix, h])
  -- The second projection after exchange is the splice of z into x.
  -- Pull back both typical conditions before intersecting over all windows.
  have windows : ∀ᶠ p in residual (Ω × Ω), ∀ F : Window,
      ∀ v ∈ RowCore.sectionList (residual Ω) A F p.2, K v ⊆ P p.1 := by
    apply eventually_countable_forall.mpr
    intro F
    have pull : Tendsto (fun p : Ω × Ω => RowCore.mix F p.2 p.1)
        (residual (Ω × Ω)) (residual Ω) :=
      tendsto_residual_of_isOpenMap (continuous_snd.comp (RowCore.exchange F).continuous)
        (isOpenMap_snd.comp (RowCore.exchange F).isOpenMap)
    filter_upwards [pull.eventually (RowCore.sec_le RowCore.cat_theory reg F),
      pull.eventually components] with p hsec hcomp v hv y hy
    rw [RowCore.sec_mix (Subset.rfl : (F : Set ℕ) ⊆ F)] at hsec
    rw [← same F p.2 p.1]
    exact (hcomp y).mpr ⟨v, hsec hv, hy⟩
  have incl : ∀ᶠ p in residual (Ω × Ω), P p.2 ⊆ P p.1 := by
    have snd : Tendsto Prod.snd (residual (Ω × Ω)) (residual Ω) :=
      tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd
    filter_upwards [windows, snd.eventually components, snd.eventually cap]
      with p hw hcomp hc y hy
    obtain ⟨v, hv, hyv⟩ := (hcomp y).mp hy
    obtain ⟨F, hF⟩ := hc v hv
    exact hw F v hF hyv
  have eq : ∀ᶠ p in residual (Ω × Ω), P p.2 = P p.1 := by
    have swap := tendsto_residual_of_isOpenMap continuous_swap (Homeomorph.prodComm Ω Ω).isOpenMap
    filter_upwards [incl, swap.eventually incl] with p h₁ h₂
    exact Subset.antisymm h₁ h₂
  -- Extract a Borel core without any regularity assumption on the interpretation K.
  obtain ⟨G, hG, hd, heq⟩ := eventually_residual.mp eq
  have hres := residual_of_dense_Gδ hG hd
  refine ⟨⟨G, hG.measurableSet, hres, heq⟩, ?_, ?_⟩
  · intro s _ hs
    filter_upwards [hres] with p hp
    rw [← heq p hp]
    exact hs p.2
  · obtain ⟨z, hz⟩ := (TauCeti.eventually_eventually_right_of_mem_residual hres).exists
    obtain ⟨y, hy⟩ := ne z
    exact ⟨y, hz.mono fun x hx => (heq (x, z) hx) ▸ hy⟩
