module
public import PrintedCorsonBanachEmbeddingExclusion
public import Solution
public import PrintedCompactRadonKernel
import all PrintedCompactRadonKernel
public section
open MeasureTheory Set Function Topology Filter
open scoped ENNReal NNReal Topology BigOperators CompactlySupported
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section SignedAtomCompactChartCover
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

@[expose] def signedAtomRelation (b : ℝ≥0) : Set (X×Y) :=
  {z | 1/(b:ℝ)≤(compactBanachVariationKernel T z.2).real {z.1}}

theorem variation_kernel_totalScore_measurable :
    Measurable (fun z : X×Y=>(compactBanachVariationKernel T z.2).real univ) := by
  have h₁ := (compactBanachVariationKernel_lowerSemi T (f:=1)
    (show 0≤(1 : C(X,ℝ)) from fun _=>zero_le_one)).comp
    (continuous_snd : Continuous (Prod.snd : X×Y→Y))
  have hEq : (fun w : X×Y=>∫ x,(1 : C(X,ℝ)) x ∂compactBanachVariationKernel T w.2)=
      (fun w=>(compactBanachVariationKernel T w.2).real univ) := by
    funext w
    simp [integral_const]
  exact hEq ▸ h₁.measurable

theorem keep_positive_compact_inside_lusin_piece
    (ζ : Measure (X×Y)) [IsFiniteMeasure ζ] [ζ.Regular]
    {D W : Set (X×Y)} (hD : MeasurableSet D) (hW : IsCompact W)
    (hTail : ζ Wᶜ<ζ D) :
    ∃ B : Set (X×Y),B⊆D∩W ∧ IsCompact B ∧ 0<ζ B := by
  apply (hD.inter hW.measurableSet).exists_lt_isCompact_of_ne_top (measure_ne_top _ _)
  by_contra! H
  have hz : ζ (D∩W)=0 := le_antisymm H bot_le
  have hu : (D∩W)∪(D∩Wᶜ)=D := by rw [←inter_union_distrib_left,union_compl_self,inter_univ]
  have hle := measure_union_le (μ:=ζ) (D∩W) (D∩Wᶜ)
  rw [hu,hz,zero_add] at hle
  exact hTail.not_ge (hle.trans (measure_mono inter_subset_right))

theorem signedAtom_positive_measurable_piece_has_compact_single_valued_chart
    {b : ℝ≥0} (hb : 0<b) (ζ : Measure (X×Y)) [IsFiniteMeasure ζ] [ζ.Regular]
    {D : Set (X×Y)} (hD : MeasurableSet D) (hDR : D⊆signedAtomRelation T b) (hP : 0<ζ D) :
    ∃ C : Set (X×Y), C⊆D ∧ IsCompact C ∧ 0<ζ C ∧ InjOn Prod.snd C := by
  obtain ⟨W,hW,hTail,hCont⟩ := compact_radon_real_lusin ζ
    (variation_kernel_totalScore_measurable T) hP.ne'
  obtain ⟨B,hB,hBC,hBP⟩ := keep_positive_compact_inside_lusin_piece ζ hD hW hTail
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hBC
  let i : B→X×Y := Subtype.val
  let ζ₀ := ζ.comap i
  obtain ⟨hFin,hReg⟩ := finiteRadon_comap_closedEmbedding ζ hBC.isClosed.isClosedEmbedding_subtypeVal
  letI : IsFiniteMeasure ζ₀ := hFin
  letI : ζ₀.Regular := hReg
  let p : C(B,X) := ⟨fun w=>w.val.1,continuous_fst.comp continuous_subtype_val⟩
  let q : C(B,Y) := ⟨fun w=>w.val.2,continuous_snd.comp continuous_subtype_val⟩
  let K (w : B) := compactBanachVariationKernel T (q w)
  letI (w : B) : IsFiniteMeasure (K w) := by dsimp [K]; infer_instance
  letI (w : B) : (K w).Regular := by dsimp [K]; infer_instance
  have hIncl : Continuous (fun w : B=>(⟨w.val,(hB w.prop).2⟩ : W)) :=
    continuous_subtype_val.subtype_mk _
  have hK : RadonKernelChartContinuous K :=
    compactBanachVariationKernel_chart T q (hCont.comp hIncl)
  have hζImage (E : Set B) (hE : MeasurableSet E) : ζ₀ E=ζ (i '' E) :=
    Measure.comap_apply i (MeasurableEmbedding.subtype_coe hBC.measurableSet).injective
      (MeasurableEmbedding.subtype_coe hBC.measurableSet).measurableSet_image' _ hE
  have hU : ζ₀ univ=ζ B := by
    rw [hζImage univ MeasurableSet.univ, image_univ]
    exact congrArg ζ Subtype.range_val
  have hAtom : ∀ w : B,0<(K w).real {p w} := by
    intro w
    have hh : 1/(b:ℝ)≤(K w).real {p w} := hDR (hB w.prop).1
    exact (one_div_pos.mpr (by exact_mod_cast hb)).trans_le hh
  have hPos : 0<ζ₀ {w : B | 0<(K w).real {p w}} := by
    rw [show {w : B | 0<(K w).real {p w}}=univ from eq_univ_of_forall hAtom,hU]
    exact hBP
  obtain ⟨C,hC,hCP,hCinj⟩ := positive_moving_atom_has_compact_injective_sheet K p ζ₀ q
    (fun x y h=>Subtype.ext h) (fun x y h=>congrArg (compactBanachVariationKernel T) h) hK hPos
  refine ⟨i '' C,?_,hC.image continuous_subtype_val,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact (hB z.prop).1
  · rwa [←hζImage C hC.measurableSet]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg i (hCinj hx hy hxy)

/-- Lemma 11.9.3 on the full Borel product. No measurability of the
unrestricted large-atom relation is asserted or needed. -/
theorem printed_signed_atom_compact_single_valued_chart {b : ℝ≥0} (hb : 0<b)
    (ζ : Measure (X×Y)) [IsFiniteMeasure ζ] [ζ.Regular]
    (A : ℕ→Set (X×Y)) (hA : ∀ n,IsCompact (A n) ∧ A n⊆signedAtomRelation T b)
    (hFull : ζ (⋃ n,A n)ᶜ=0) :
    ∃ S : Set (Set (X×Y)), S.Countable ∧
      (∀ C∈S,IsCompact C ∧ C⊆signedAtomRelation T b ∧ InjOn Prod.snd C) ∧
      ζ (⋃₀ S)ᶜ=0 := by
  classical
  let D := {C : Set (X×Y) // IsCompact C ∧ C⊆signedAtomRelation T b ∧ InjOn Prod.snd C}
  obtain ⟨J,hJ,hCover⟩ := finiteMeasure_countable_essential_cover ζ
    (fun j : D=>j.val) (fun j=>j.prop.1.measurableSet)
  let S := Subtype.val '' J
  have hS : S.Countable := hJ.image _
  have hSgood : ∀ C∈S,IsCompact C ∧ C⊆signedAtomRelation T b ∧ InjOn Prod.snd C := by
    rintro C ⟨j,_,rfl⟩
    exact j.prop
  let U := ⋃₀ S
  have hU : U=⋃ j : J,j.val.val := by
    ext x
    constructor
    · rintro ⟨C,⟨j,hj,rfl⟩,hC⟩
      exact mem_iUnion.mpr ⟨⟨j,hj⟩,hC⟩
    · rintro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨j.val.val,mem_image_of_mem _ j.prop,hj⟩
  letI : Countable J := hJ.to_subtype
  have hUM : MeasurableSet U := by rw [hU]; exact MeasurableSet.iUnion (fun j : J=>j.val.prop.1.measurableSet)
  refine ⟨S,hS,hSgood,?_⟩
  change ζ Uᶜ=0
  by_contra H
  obtain ⟨n,hn⟩ : ∃ n,0<ζ (A n∩Uᶜ) := by
    by_contra! hNo
    have hz : ζ (⋃ n,A n∩Uᶜ)=0 :=
      measure_iUnion_null (fun n=>le_antisymm (hNo n) bot_le)
    have hsub : Uᶜ⊆(⋃ n,A n∩Uᶜ)∪(⋃ n,A n)ᶜ := by
      intro x hx
      by_cases h : x∈⋃ n,A n
      · obtain ⟨n,hn⟩ := mem_iUnion.mp h
        exact Or.inl (mem_iUnion.mpr ⟨n,hn,hx⟩)
      · exact Or.inr h
    exact H (le_antisymm ((measure_mono hsub).trans_eq (measure_union_null hz hFull)) bot_le)
  have hM : MeasurableSet (A n∩Uᶜ) := (hA n).1.measurableSet.inter hUM.compl
  have hR : A n∩Uᶜ⊆signedAtomRelation T b := inter_subset_left.trans (hA n).2
  obtain ⟨C,hC,hCC,hCP,hCI⟩ := signedAtom_positive_measurable_piece_has_compact_single_valued_chart
    T hb ζ hM hR hn
  let j : D := ⟨C,hCC,hC.trans hR,hCI⟩
  have hZ := hCover j
  change (ζ (C \ ⋃ j : J,j.val.val))=0 at hZ
  rw [←hU] at hZ
  have hdisj : C\U=C := by
    ext x
    exact ⟨fun h=>h.1,fun h=>⟨h,(hC h).2⟩⟩
  exact hCP.ne' (hdisj ▸ hZ)

#print axioms signedAtom_positive_measurable_piece_has_compact_single_valued_chart
#print axioms printed_signed_atom_compact_single_valued_chart
end SignedAtomCompactChartCover
end
end InvariantsAndUniversality.MeasureGeometry
