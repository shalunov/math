module
public import SKNativeThresholdScale

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current
open scoped ENNReal Classical
namespace SKCold

private theorem originalOpenMatrix_monotone {n : ℕ} {g : ℝ} (hg : 0≤g)
    {J K : Fin (n+1) → Fin (n+1) → ℝ} (hJ : ∀ i j,0≤J i j)
    (hJK : ∀ i j,J i j≤K i j) (a b : Fin (n+1)) :
    spinExpect (bondAction (meshSrc n) (meshDst n) (openMatrixJ g J)) (endpointParity a b)≤
    spinExpect (bondAction (meshSrc n) (meshDst n) (openMatrixJ g K)) (endpointParity a b) := by
  refine originalSpin_expect_boundary_delete (meshSrc n) (meshDst n) ?_ ?_ _
  · intro e
    cases e with
    | inl i => exact hg
    | inr i => exact hJ i.1 i.2
  · intro e
    cases e with
    | inl i => exact le_rfl
    | inr i => exact hJK i.1 i.2

private theorem openSampleMatrix_size_mono {Γ β T U : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    (hTU : T≤U) {K : ColdIterBath} (hKn : ∀ x,0≤K.val x) (m : ℕ) (a b : Fin (m+1)) :
    spinExpect (bondAction (meshSrc m) (meshDst m)
        (openMatrixJ (meshFreeBond (rho Γ (circleCellStep β m)))
          (sampleRetardedMatrix (circleCellTag β m) T K.val))) (endpointParity a b)≤
    spinExpect (bondAction (meshSrc m) (meshDst m)
        (openMatrixJ (meshFreeBond (rho Γ (circleCellStep β m)))
          (sampleRetardedMatrix (circleCellTag β m) U K.val))) (endpointParity a b) := by
  let W : ℝ → Fin (m+1) → Fin (m+1) → ℝ :=
    fun X => sampleRetardedMatrix (circleCellTag β m) X K.val
  have hW (i j : Fin (m+1)) : 0≤W T i j := sampleRetardedMatrix_nonneg _ _ hKn i j
  have hWV (i j : Fin (m+1)) : W T i j≤W U i j :=
    sampleRetardedMatrix_mono (circleCellTag_meas β m) hTU K.property.1 K.property.1
      zero_le_one zero_le_one K.property.2 K.property.2 hKn (fun _ => le_rfl) i j
  exact originalOpenMatrix_monotone (meshFreeBond_nonneg (rho_range hΓ (circleCellStep_pos hβ m)).1
      (rho_range hΓ (circleCellStep_pos hβ m)).2) hW hWV a b

private theorem aliasGibbsPair_open_size_mono (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ β T U s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (hTU : T≤U) {K : ColdIterBath} (hKn : ∀ x,0≤K.val x) (m : ℕ) :
    aliasGibbsPair μ β T K.val m s t≤aliasGibbsPair μ β U K.val m s t := by
  calc
    _ = _ := aliasGibbsPair_open μ prior hΓ hβ T m K.property.1 zero_le_one K.property.2 s t
    _ ≤ _ := openSampleMatrix_size_mono hΓ hβ hTU hKn m (circleCellTag β m s) (circleCellTag β m t)
    _ = _ := (aliasGibbsPair_open μ prior hΓ hβ U m K.property.1 zero_le_one K.property.2 s t).symm


/-- The two marks lie within both windows. This is the exact
containing-window comparison needed for cofinal physical dilation. -/
theorem containingWindow_pair_size_mono {μ : Measure PathP} [IsProbabilityMeasure μ]
    {r T U s t : ℝ} (prior : RateP r μ) (hr : 0<r) (hTU : T≤U)
    (hs : s∈Icc (-T) T) (ht : t∈Icc (-T) T)
    {K : ColdIterBath} (hn : ∀ t,0≤K.val t) :
    freeResponse μ T K.val (fun y=>signP y s*signP y t)≤
    freeResponse μ U K.val (fun y=>signP y s*signP y t) := by
  let β := 2*(U+1)
  have hβ : 0<β := by dsimp [β]; linarith [hs.1,hs.2]
  have hU : U<β/2 := by dsimp [β]; linarith
  have hT := hTU.trans_lt hU
  have hsub : Icc (-T) T⊆Icc (-U) U := Icc_subset_Icc (neg_le_neg hTU) hTU
  apply le_of_tendsto_of_tendsto'
    (aliasGibbsPair_open_limit (μ:=μ) hβ hT hs ht K.property.1 K.property.2)
    (aliasGibbsPair_open_limit (μ:=μ) hβ hU (hsub hs) (hsub ht) K.property.1 K.property.2)
  exact aliasGibbsPair_open_size_mono μ prior hr hβ hTU hn

theorem originalContainingWindowSizeMono {μ : Measure PathP} [IsProbabilityMeasure μ]
    {r : ℝ} (prior : RateP r μ) (hr : 0<r) :
    ContainingWindowSizeMono μ := by
  intro T U s t hTU hs ht K hn
  exact containingWindow_pair_size_mono (T:=T) (U:=U) (s:=s) (t:=t) (K:=K) prior hr hTU hs ht hn

end SKCold
end
#print axioms SKCold.containingWindow_pair_size_mono
#print axioms SKCold.originalContainingWindowSizeMono
