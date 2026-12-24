import IUCategoryProjectionPreservingAbsorptionStock

namespace InvariantsUniversality.Chapter4.CategoryAbsorption
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1400000

def stripUnion {X : Type*} (M : Set X) : Set (X×X) :=
  {p | p.1∈M ∨ p.2∈M}

private theorem preimage_meagre_of_closed_nowhere_dense {Z X : Type*}
    [TopologicalSpace Z] [TopologicalSpace X] (p : Z→X)
    (hp : ∀ K : Set X,IsClosed K → IsNowhereDense K → IsNowhereDense (p ⁻¹' K))
    {N : Set X} (hN : IsMeagre N) : IsMeagre (p ⁻¹' N) := by
  obtain ⟨A,hA,hc,hs⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hN
  have hK : (closure '' A).Countable := hc.image _
  have hU : IsMeagre (⋃ K ∈ closure '' A,p ⁻¹' K) :=
    isMeagre_biUnion hK (fun K hK=>by
      obtain ⟨S,hS,rfl⟩ := hK
      exact (hp _ isClosed_closure (hA _ hS).closure).isMeagre)
  refine hU.mono ?_
  intro z hz
  obtain ⟨K,hK,hzK⟩ := mem_sUnion.mp (hs hz)
  exact mem_iUnion₂.mpr ⟨closure K,⟨K,hK,rfl⟩,subset_closure hzK⟩

private theorem meagre_borel_hull {X : Type*} [TopologicalSpace X]
    (M : Set X) (hM : IsMeagre M) :
    ∃ N : Set X,@MeasurableSet X (borel X) N ∧ IsMeagre N ∧ M⊆N := by
  have hm : Mᶜ ∈ residual X := hM
  obtain ⟨A,hA,hd,hAc,hsub⟩ := mem_residual_iff.mp hm
  let D := ⋂₀ A
  let _ : MeasurableSpace X := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  have hmD : D∈residual X := mem_residual_iff.mpr ⟨A,hA,hd,hAc,subset_rfl⟩
  have hgD : IsGδ D := IsGδ.sInter (fun T hT=>(hA T hT).isGδ) hAc
  exact ⟨Dᶜ,hgD.measurableSet.compl,by simpa only [IsMeagre,compl_compl] using hmD,
    by simpa only [compl_compl] using (compl_subset_compl.mpr hsub)⟩

/-- The exact strip/physical projection alternative in 4.4.3.
The surviving Polish source is a closed subset of one analytic
presentation; it is not a selection separately from its two fibers. -/
theorem analytic_strips_or_category_pair {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {B : Set (X×X)} (hB : AnalyticSet B) :
    (∃ M : Set X,@MeasurableSet X (borel X) M ∧ IsMeagre M ∧ B⊆stripUnion M) ∨
    (∃ (Z : Type) (t : TopologicalSpace Z) (_ : @PolishSpace Z t) (_ : Nonempty Z)
      (p : Z→X×X), @Continuous _ _ t _ p ∧ range p ⊆ B ∧
      Tendsto (Prod.fst ∘ p) (@residual Z t) (residual X) ∧
      Tendsto (Prod.snd ∘ p) (@residual Z t) (residual X)) := by
  by_cases hsmall : ∃ M : Set X,IsMeagre M ∧ B⊆stripUnion M
  · obtain ⟨M,hm,hs⟩ := hsmall
    obtain ⟨N,hN,hNm,hMN⟩ := meagre_borel_hull M hm
    exact Or.inl ⟨N,hN,hNm,fun z hz=>(hs hz).imp (fun hz=>hMN hz) (fun hz=>hMN hz)⟩
  · right
    obtain ⟨f,hf,hfB⟩ : ∃ f : (ℕ→ℕ)→X×X,Continuous f ∧ range f=B := by
      rw [AnalyticSet] at hB
      rcases hB with hB | hB
      · exact (hsmall ⟨∅,IsMeagre.empty,hB.symm ▸ empty_subset _⟩).elim
      · exact hB
    let W := ℕ→ℕ
    let A := {U ∈ countableBasis W | ∃ M : Set X,IsMeagre M ∧ f '' U⊆stripUnion M}
    have hAc : Countable A := (countable_countableBasis W).mono (fun _ h=>h.1)
    choose N hN hCov using fun U : A=>U.2.2
    let N₀ : Set X := ⋃ U : A,N U
    have hN₀ : IsMeagre N₀ := isMeagre_iUnion hN
    let S := ⋃₀ A
    have oS : IsOpen S := isOpen_sUnion (fun U hU=>isOpen_of_mem_countableBasis hU.1)
    let Z := Sᶜ
    have hcZ : IsClosed Z := oS.isClosed_compl
    have hSmallS : f '' S⊆stripUnion N₀ := by
      rintro _ ⟨w,hw,rfl⟩
      obtain ⟨U,hU,hwU⟩ := mem_sUnion.mp hw
      exact (hCov ⟨U,hU⟩ (mem_image_of_mem _ hwU)).imp
        (fun h=>subset_iUnion N ⟨U,hU⟩ h) (fun h=>subset_iUnion N ⟨U,hU⟩ h)
    have hNZ : Nonempty Z := by
      by_contra! h
      have hu : S=univ := eq_univ_iff_forall.mpr (fun x=>by
        by_contra hx
        exact h.false ⟨x,hx⟩)
      exact hsmall ⟨N₀,hN₀,by rw [←hfB,←image_univ,←hu]; exact hSmallS⟩
    let g (z : Z) := f z.val
    have hg : Continuous g := hf.comp continuous_subtype_val
    have hclosed {r : X×X→X} (hr : Continuous r) (hrStrip : ∀ z M,r z∈M → z∈stripUnion M)
        (K : Set X) (hK : IsClosed K) (hnK : IsNowhereDense K) :
        IsNowhereDense ((r ∘ g) ⁻¹' K) := by
      have hkclosed : IsClosed ((r ∘ g) ⁻¹' K) := hK.preimage (hr.comp hg)
      rw [hkclosed.isNowhereDense_iff]
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨U,oU,hU⟩ := isOpen_induced_iff.mp
        (isOpen_interior : IsOpen (interior ((r ∘ g) ⁻¹' K)))
      have hzU : z.val∈U := by
        change z∈(Subtype.val : Z→W) ⁻¹' U
        rwa [hU]
      obtain ⟨V,hVB,hzV,hVU⟩ := (isBasis_countableBasis W).exists_subset_of_mem_open hzU oU
      have hVstr : f '' V⊆stripUnion (N₀ ∪ K) := by
        rintro _ ⟨w,hw,rfl⟩
        by_cases h : w∈S
        · exact (hSmallS (mem_image_of_mem _ h)).imp (Or.inl) (Or.inl)
        · let v : Z := ⟨w,h⟩
          have hv : v∈interior ((r ∘ g) ⁻¹' K) := by
            rw [←hU]
            exact hVU hw
          have hvK : v∈(r ∘ g) ⁻¹' K := interior_subset hv
          exact (hrStrip (f w) K hvK).imp (Or.inr) (Or.inr)
      exact z.2 (mem_sUnion.mpr ⟨V,⟨hVB,⟨N₀ ∪ K,hN₀.union hnK.isMeagre,hVstr⟩⟩,hzV⟩)
    have hTc {r : X×X→X} (hr : Continuous r) (hrStrip : ∀ z M,r z∈M → z∈stripUnion M) :
        Tendsto (r ∘ g) (residual Z) (residual X) := by
      intro E hE
      have hM : IsMeagre Eᶜ := by simpa only [IsMeagre,compl_compl] using hE
      change ((r ∘ g) ⁻¹' E) ∈ residual Z
      simpa only [IsMeagre,preimage_compl,compl_compl] using
        (preimage_meagre_of_closed_nowhere_dense (r ∘ g) (hclosed hr hrStrip) hM)
    refine ⟨Z,inferInstance,hcZ.polishSpace,hNZ,g,hg,?_,
      hTc continuous_fst (fun _ _ h=>Or.inl h),
      hTc continuous_snd (fun _ _ h=>Or.inr h)⟩
    rintro _ ⟨z,rfl⟩
    rw [←hfB]
    exact ⟨z.val,rfl⟩

#print axioms analytic_strips_or_category_pair
end
end InvariantsUniversality.Chapter4.CategoryAbsorption
