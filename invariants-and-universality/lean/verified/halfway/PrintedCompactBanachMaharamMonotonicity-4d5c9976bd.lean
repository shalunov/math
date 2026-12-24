module
public import PrintedSignedAtomTransport
public import PrintedSignedAtomCompactSingleValuedChart
public import PrintedCorsonBanachEmbeddingExclusion
public import PrintedCompactRadonKernel
import all PrintedCompactRadonKernel
public import MeasureGeometry
import all MeasureGeometry
public import LocalMultiplicityIntegrated
public import OriginalFibreMaharamRecovered
import all OriginalFibreMaharamRecovered
public import Mathlib.Order.Zorn
public section
open MeasureTheory Set Function Topology Filter
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000
section MeasuredPositiveInjectiveCharts
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

theorem compact_single_valued_law_retains_second_eventTrace
    (θ : Measure (X×Y)) {C : Set (X×Y)} (hC : IsCompact C)
    (hInj : InjOn Prod.snd C) (hθ : θ Cᶜ=0) :
    EventTrace (Prod.snd : X×Y→Y) θ := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let q : C→Y := fun w=>w.val.2
  have hq : Continuous q := continuous_snd.comp continuous_subtype_val
  have hqI : Injective q := fun x y h=>Subtype.ext (hInj x.prop y.prop h)
  have hqE : MeasurableEmbedding q := (hq.isClosedEmbedding hqI).measurableEmbedding
  intro A hA
  let D := q '' ((Subtype.val : C→X×Y) ⁻¹' A)
  have hD : MeasurableSet D := hqE.measurableSet_image' (continuous_subtype_val.measurable hA)
  refine ⟨D,hD,?_⟩
  have hFull : ∀ᵐ w ∂θ,w∈C := ae_iff.mpr hθ
  filter_upwards [hFull] with w hw
  apply propext
  constructor
  · intro h
    exact ⟨⟨w,hw⟩,h,rfl⟩
  · rintro ⟨v,hv,he⟩
    have h : v=⟨w,hw⟩ := hqI he
    have he' : v.val=w := congrArg Subtype.val h
    exact he' ▸ hv

/-- Literal measure type transport engine: a positive compact restriction
has the same whole measured event algebra under both actual projections,
and its first marginal is a nonzero submeasure of the original prior. -/
theorem signedAtom_positive_chart_measured_projection_isomorphism
    {b : ℝ≥0} (hb₁ : 1≤b) (hNorm : ‖T‖≤1)
    (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖)
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] :
    ∃ (C : Set (X×Y)) (θ : Measure (X×Y)) (_ : IsFiniteMeasure θ),
      IsCompact C ∧ C⊆signedAtomRelation T b ∧ InjOn Prod.snd C ∧
      θ.Regular ∧ θ Cᶜ=0 ∧ 0<θ univ ∧ θ.map Prod.fst≤μ ∧
      ∃ e : EventMeasureAlgebra (θ.map Prod.fst) ≃o EventMeasureAlgebra (θ.map Prod.snd),
        (∀ u,measureAlgebraPullback continuous_snd.measurable θ (e u) =
          measureAlgebraPullback continuous_fst.measurable θ u) ∧
        (∀ u,(e u).1 univ=u.1 univ) ∧ (∀ u,e uᶜ=(e u)ᶜ) := by
  classical
  obtain ⟨ζ,hζP,hζR,hMap,⟨A,hA,hFull⟩,e,he,_,_⟩ :=
    (printed_signed_atom_transport T hb₁ hNorm hb).2.2 μ
  letI : IsProbabilityMeasure ζ := hζP
  letI : ζ.Regular := hζR
  obtain ⟨S,hS,hSC,hSU⟩ := printed_signed_atom_compact_single_valued_chart
    T (zero_lt_one.trans_le hb₁) ζ A hA hFull
  obtain ⟨C,hCS,hPos⟩ : ∃ C∈S,0<ζ C := by
    by_contra! H
    letI : Countable ↥S := hS.to_subtype
    have hf : ⋃₀ S=⋃ C : S,C.val := by
      ext w
      constructor
      · rintro ⟨C,hCS,hw⟩
        exact mem_iUnion.mpr ⟨⟨C,hCS⟩,hw⟩
      · intro hw
        obtain ⟨C,hC⟩ := mem_iUnion.mp hw
        exact ⟨C.val,C.prop,hC⟩
    have hZero : ζ (⋃₀ S)=0 := by
      rw [hf]
      exact measure_iUnion_null (fun C : S=>le_antisymm (H C.val C.prop) bot_le)
    have hUniv := measure_union_null hZero hSU
    rw [union_compl_self,measure_univ] at hUniv
    exact one_ne_zero hUniv
  obtain ⟨hC,hR,hQi⟩ := hSC C hCS
  let θ := ζ.restrict C
  have hθ : θ Cᶜ=0 := by
    change ζ.restrict C Cᶜ=0
    rw [Measure.restrict_apply hC.measurableSet.compl,compl_inter_self,measure_empty]
  letI : θ.Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  have hθP : 0<θ univ := by simpa [θ] using hPos
  have hp : Measurable (Prod.fst : X×Y→X) := continuous_fst.measurable
  have hq : Measurable (Prod.snd : X×Y→Y) := continuous_snd.measurable
  have hMarg : θ.map Prod.fst≤μ := by
    rw [←hMap]
    exact Measure.map_mono Measure.restrict_le_self hp
  have hFullTrace : EventTrace Prod.fst ζ :=
    (measureAlgebraPullback_surjective_iff_eventTrace hp ζ).mp (fun u=>by
      obtain ⟨v,hv⟩ := e.surjective u
      exact ⟨v,(he v).symm.trans hv⟩)
  have hTr : EventTrace Prod.fst θ := by
    intro E hE
    obtain ⟨F,hF,hEF⟩ := hFullTrace E hE
    exact ⟨F,hF,hEF.filter_mono (ae_mono Measure.restrict_le_self)⟩
  have hQr := compact_single_valued_law_retains_second_eventTrace θ hC hQi hθ
  let ep := measureAlgebraIso_of_eventTrace hp θ hTr
  let eq := measureAlgebraIso_of_eventTrace hq θ hQr
  refine ⟨C,θ,inferInstance,hC,hR,hQi,inferInstance,hθ,hθP,hMarg,ep.trans eq.symm,?_,?_,?_⟩
  · intro u
    exact eq.apply_symm_apply (ep u)
  · intro u
    have h₁ := measureAlgebraIso_mass hp θ hTr u
    have h₂ := measureAlgebraIso_mass hq θ hQr (eq.symm (ep u))
    change _ = _
    change (eq (eq.symm (ep u))).val univ=(eq.symm (ep u)).val univ at h₂
    rw [eq.apply_symm_apply] at h₂
    exact h₂.symm.trans h₁
  · intro u
    change eq.symm (ep uᶜ)=(eq.symm (ep u))ᶜ
    apply eq.injective
    rw [eq.apply_symm_apply]
    change measureAlgebraPullback hp θ uᶜ=
      measureAlgebraPullback hq θ ((eq.symm (ep u))ᶜ)
    rw [measureAlgebraPullback_complement hp θ,measureAlgebraPullback_complement hq θ]
    exact congrArg (·ᶜ) (eq.apply_symm_apply (ep u)).symm

#print axioms compact_single_valued_law_retains_second_eventTrace
#print axioms signedAtom_positive_chart_measured_projection_isomorphism
end MeasuredPositiveInjectiveCharts
section ActualTransposeDominatingMeasure
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

/-- Transpose a physical finite Radon test by the genuine variation kernel.
Only compact tests are needed; no independent global kernel Borel assumption. -/
theorem signedAtom_actual_transpose_has_compact_section_formula
    (τ : Measure Y) [IsFiniteMeasure τ] [τ.Regular] :
    ∃ (α : Measure X) (_ : IsFiniteMeasure α), α.Regular ∧
      ∀ B : Set X,IsCompact B →
        α B=∫⁻ y,compactBanachVariationKernel T y B ∂τ := by
  classical
  let K := compactBanachVariationKernel T
  let t (y : Y) := (K y).real univ
  have hm : Measurable t := by
    have h₁ := (compactBanachVariationKernel_lowerSemi T (f:=1)
      (show 0≤(1 : C(X,ℝ)) from fun _=>zero_le_one)).measurable
    have he : (fun y : Y=>∫ x,(1 : C(X,ℝ)) x ∂K y)=t := by
      funext y
      simp [t,integral_const]
    exact he ▸ h₁
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  choose Yₙ hY hTail hCont using fun n=>
    compact_radon_real_lusin τ hm (ENNReal.ofReal_pos.mpr (hε n)).ne'
  have hFull : τ (⋃ n,Yₙ n)ᶜ=0 := by
    by_contra h
    have hpos := ENNReal.toReal_pos h (measure_ne_top τ _)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
    have hle := measure_mono (μ:=τ) (compl_subset_compl.mpr (subset_iUnion Yₙ n))
    have hsmall := (ENNReal.toReal_lt_toReal (measure_ne_top τ _) ENNReal.ofReal_ne_top).mpr (hTail n)
    rw [ENNReal.toReal_ofReal (hε n).le] at hsmall
    exact ((ENNReal.toReal_mono (measure_ne_top τ _) hle).trans hsmall.le).not_gt hn
  letI (y : Y) : IsFiniteMeasure (K y) := by dsimp only [K]; infer_instance
  letI (y : Y) : (K y).Regular := by dsimp only [K]; infer_instance
  let q (n : ℕ) : C(Yₙ n,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  have hK (n : ℕ) : RadonKernelChartContinuous (fun w : Yₙ n=>K w.val) := by
    have hc : Continuous (fun w : Yₙ n=>(compactBanachVariationKernel T (q n w)).real univ) := hCont n
    exact compactBanachVariationKernel_chart T (q n) hc
  letI : MeasurableSpace (Y×X) := borel _
  letI : BorelSpace (Y×X) := ⟨rfl⟩
  obtain ⟨Γ,hΓR,hΓF,hΓ,_,_⟩ := printed_compact_sections_of_positive_radon_kernel K τ
    (compactBanachVariationKernel_mass T) Yₙ hY hFull hK
  letI : Γ.Regular := hΓR
  letI : IsFiniteMeasure Γ := hΓF
  let α := Γ.map Prod.snd
  letI : IsFiniteMeasure α := Measure.isFiniteMeasure_map _ _
  letI : α.InnerRegular := Measure.InnerRegular.map_of_continuous continuous_snd
  letI : α.Regular := inferInstance
  refine ⟨α,inferInstance,inferInstance,fun B hB=>?_⟩
  change Γ.map Prod.snd B=_
  rw [Measure.map_apply continuous_snd.measurable hB.measurableSet]
  have hH : IsCompact ((Prod.snd : Y×X→X) ⁻¹' B) := (hB.isClosed.preimage continuous_snd).isCompact
  rw [hΓ _ hH]
  rfl

theorem signedAtom_compact_transpose_inequality
    {b : ℝ≥0} (hb : 0<b) (τ : Measure Y) (α : Measure X)
    (hα : ∀ B : Set X,IsCompact B→α B=∫⁻ y,compactBanachVariationKernel T y B ∂τ)
    {D : Set (X×Y)} (hD : IsCompact D) (hR : D⊆signedAtomRelation T b) :
    τ (Prod.snd '' D)≤(b:ℝ≥0∞)*α (Prod.fst '' D) := by
  let B := Prod.fst '' D
  let C := Prod.snd '' D
  have hB : IsCompact B := hD.image continuous_fst
  have hC : IsCompact C := hD.image continuous_snd
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hDom (y : Y) :
      C.indicator (fun _=>((b:ℝ≥0∞)⁻¹)) y ≤ compactBanachVariationKernel T y B := by
    by_cases hy : y∈C
    · rw [indicator_of_mem hy]
      obtain ⟨z,hz,rfl⟩ := hy
      have h : (1/(b:ℝ))≤(compactBanachVariationKernel T z.2).real B :=
        (hR hz).trans (measureReal_mono (singleton_subset_iff.mpr (mem_image_of_mem _ hz)))
      have HH := ENNReal.ofReal_le_ofReal h
      rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_div_of_pos hb',
        ENNReal.ofReal_one,one_div,ENNReal.ofReal_coe_nnreal] at HH
      exact HH
    · rw [indicator_of_notMem hy]
      exact bot_le
  have h := lintegral_mono (μ:=τ) hDom
  rw [lintegral_indicator hC.measurableSet,lintegral_const,Measure.restrict_apply_univ,←hα B hB] at h
  have h' : (b:ℝ≥0∞)*((b:ℝ≥0∞)⁻¹ * τ C)≤(b:ℝ≥0∞)*α B := by
    gcongr
  rw [←mul_assoc,ENNReal.mul_inv_cancel (by exact_mod_cast hb.ne') ENNReal.coe_ne_top,one_mul] at h'
  exact h'

#print axioms signedAtom_actual_transpose_has_compact_section_formula
#print axioms signedAtom_compact_transpose_inequality
end ActualTransposeDominatingMeasure
section ActualTransposeNonsingularity
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

/-- A law restricted to genuine large atoms cannot overlap a target test
when its source marginal is singular to the actual transposed test. -/
theorem signedAtom_chart_transfer_preserves_transposed_singularity
    {b : ℝ≥0} (hb : 0<b) (τ : Measure Y) (α : Measure X)
    (hα : ∀ B : Set X,IsCompact B→α B=∫⁻ y,compactBanachVariationKernel T y B ∂τ)
    (θ : Measure (X×Y)) [IsFiniteMeasure θ] [θ.Regular]
    {C : Set (X×Y)} (hR : C⊆signedAtomRelation T b) (hCar : θ Cᶜ=0)
    (hC : IsCompact C) (hSing : θ.map Prod.fst ⟂ₘ α) :
    θ.map Prod.snd ⟂ₘ τ := by
  classical
  obtain ⟨s,hs,hθs,hαs⟩ := hSing
  have hp : Measurable (Prod.fst : X×Y→X) := continuous_fst.measurable
  have hq : Measurable (Prod.snd : X×Y→Y) := continuous_snd.measurable
  rw [Measure.map_apply hp hs] at hθs
  let A := C∩((Prod.fst : X×Y→X) ⁻¹' sᶜ)
  have hA : MeasurableSet A := hC.measurableSet.inter (hp hs.compl)
  have hAn : θ Aᶜ=0 := by
    change θ (C ∩ ((Prod.fst : X×Y→X) ⁻¹' sᶜ))ᶜ=0
    rw [compl_inter,←preimage_compl,compl_compl]
    exact measure_union_null hCar hθs
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  choose D hDsub hD hDsmall using fun n=>
    hA.exists_isCompact_sdiff_lt (measure_ne_top θ _) (ENNReal.ofReal_pos.mpr (hε n)).ne'
  let U := ⋃ n,D n
  have hUn : θ Uᶜ=0 := by
    have hRemainder : θ (A\U)=0 := by
      by_contra h
      have hpos := ENNReal.toReal_pos h (measure_ne_top θ _)
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
      have hle : θ (A\U)≤θ (A\D n) := measure_mono (fun _ hz=>⟨hz.1,
        fun hd=>hz.2 (mem_iUnion.mpr ⟨n,hd⟩)⟩)
      have hsmall := (ENNReal.toReal_lt_toReal (measure_ne_top θ _) ENNReal.ofReal_ne_top).mpr (hDsmall n)
      rw [ENNReal.toReal_ofReal (hε n).le] at hsmall
      exact ((ENNReal.toReal_mono (measure_ne_top θ _) hle).trans hsmall.le).not_gt hn
    have hsub : Uᶜ⊆(A\U)∪Aᶜ := by
      intro z hz
      by_cases H : z∈A
      · exact Or.inl ⟨H,hz⟩
      · exact Or.inr H
    exact le_antisymm ((measure_mono hsub).trans_eq (measure_union_null hRemainder hAn)) bot_le
  let K := ⋃ n,Prod.snd '' D n
  have hKm : MeasurableSet K :=
    MeasurableSet.iUnion (fun n=>((hD n).image continuous_snd).measurableSet)
  have hKn : τ K=0 := by
    apply measure_iUnion_null
    intro n
    have hF : Prod.fst '' D n⊆sᶜ := by
      rintro _ ⟨z,hz,rfl⟩
      exact (hDsub n hz).2
    have hZ : α (Prod.fst '' D n)=0 := measure_mono_null hF hαs
    have h := signedAtom_compact_transpose_inequality T hb τ α hα (hD n)
      ((hDsub n).trans (inter_subset_left.trans hR))
    rw [hZ,mul_zero] at h
    exact le_antisymm h bot_le
  refine ⟨Kᶜ,hKm.compl,?_,by simpa using hKn⟩
  rw [Measure.map_apply hq hKm.compl]
  refine measure_mono_null ?_ hUn
  intro z hz hzu
  obtain ⟨n,hn⟩ := mem_iUnion.mp hzu
  exact hz (mem_iUnion.mpr ⟨n,mem_image_of_mem _ hn⟩)

#print axioms signedAtom_chart_transfer_preserves_transposed_singularity
end ActualTransposeNonsingularity
section CountableOverlapForTransportedBanks
universe uk ux uy uJ
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
variable {J : Type uJ}
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

theorem finite_test_nonsingular_to_countably_many_singular_laws
    (α : Measure X) [IsFiniteMeasure α] (μ : J→Measure X)
    (hSep : Pairwise (fun i j=>μ i ⟂ₘ μ j)) :
    {j | ¬μ j ⟂ₘ α}.Countable := by
  let r (j : J) := μ j ⊓ α
  have hr (j : J) : IsFiniteMeasure (r j) :=
    isFiniteMeasure_of_le α inf_le_right
  have hac (j : J) : r j ≪ α := Measure.absolutelyContinuous_of_le inf_le_right
  have hsep : Pairwise (fun i j=>r i ⟂ₘ r j) :=
    fun i j h=> (hSep h).mono inf_le_left inf_le_left
  have hCount := LocalMultiplicity.countable_nonzero_singular_finite_bank α r hr hac hsep
  apply hCount.mono
  intro j hj h0
  exact hj (Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr h0))

/-- Countably many overlaps against each fixed physical target test. The
choice of charts is made before the quantifier over tests. -/
theorem signedAtom_retained_chart_bank_countable_overlap
    {b : ℝ≥0} (hb : 0<b)
    (μ : J→Measure X) (hSep : Pairwise (fun i j=>μ i ⟂ₘ μ j))
    (C : J→Set (X×Y)) (θ : J→Measure (X×Y))
    (hθf : ∀ j,IsFiniteMeasure (θ j)) (hθr : ∀ j,(θ j).Regular)
    (hC : ∀ j,IsCompact (C j) ∧ C j⊆signedAtomRelation T b ∧ (θ j) (C j)ᶜ=0)
    (hP : ∀ j,(θ j).map Prod.fst≤μ j) :
    ∀ (τ : Measure Y) [IsFiniteMeasure τ] [τ.Regular],
      {j | ¬(θ j).map Prod.snd ⟂ₘ τ}.Countable := by
  intro τ hτ hτR
  obtain ⟨α,hαF,_,hα⟩ := signedAtom_actual_transpose_has_compact_section_formula T τ
  letI : IsFiniteMeasure α := hαF
  have hCount := finite_test_nonsingular_to_countably_many_singular_laws α μ hSep
  apply hCount.mono
  intro j hj hjs
  letI : IsFiniteMeasure (θ j) := hθf j
  letI : (θ j).Regular := hθr j
  obtain ⟨hCj,hR,hCar⟩ := hC j
  exact hj (signedAtom_chart_transfer_preserves_transposed_singularity T hb τ α hα
    (θ j) hR hCar hCj (hjs.mono (hP j) le_rfl))

#print axioms finite_test_nonsingular_to_countably_many_singular_laws
#print axioms signedAtom_retained_chart_bank_countable_overlap
end CountableOverlapForTransportedBanks
section AbsoluteMaharamTypesViaEventTrace
universe u
variable {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable bank generates the measure algebra modulo null changes,
with the literal countably additive generated sigma-field. -/
@[expose] def AbsoluteMeasuredGenerators (μ : Measure X) (S : Set (Set X)) : Prop :=
  (∀ V∈S,MeasurableSet V) ∧ ∀ A : Set X,MeasurableSet A →
    ∃ B : Set X,@MeasurableSet X (MeasurableSpace.generateFrom S) B ∧ A=ᵐ[μ] B

@[expose] def absoluteMeasuredTypes (μ : Measure X) : Set Cardinal.{u} :=
  {κ | ∃ S : Set (Set X),AbsoluteMeasuredGenerators μ S ∧ Cardinal.mk ↥S=κ}

@[expose] def absoluteMeasuredType (μ : Measure X) : Cardinal.{u} :=
  sInf (absoluteMeasuredTypes μ)

theorem absoluteMeasuredType_min (μ : Measure X) :
    IsLeast (absoluteMeasuredTypes μ) (absoluteMeasuredType μ) := by
  have h : (absoluteMeasuredTypes μ).Nonempty := by
    let S : Set (Set X) := {A | MeasurableSet A}
    exact ⟨Cardinal.mk ↥S,S,⟨fun _ h=>h,fun A hA=>⟨A,
      MeasurableSpace.measurableSet_generateFrom hA,Filter.EventuallyEq.rfl⟩⟩,rfl⟩
  exact ⟨csInf_mem h,fun _ h=>csInf_le' h⟩

/-- The two actual banks may have uncountably many individual null errors.
Only a countable collection is used at each generation step. -/
theorem generateFrom_bank_ae_congruence {I : Type*} {μ : Measure X}
    (A B : I→Set X) (h : ∀ i,A i=ᵐ[μ] B i) :
    ∀ C : Set X,@MeasurableSet X (MeasurableSpace.generateFrom (range A)) C →
      ∃ D : Set X,@MeasurableSet X (MeasurableSpace.generateFrom (range B)) D ∧ C=ᵐ[μ] D := by
  classical
  intro C hC
  induction C,hC using MeasurableSpace.generateFrom_induction with
  | hC C hC _ =>
    obtain ⟨i,rfl⟩ := hC
    exact ⟨B i,MeasurableSpace.measurableSet_generateFrom (mem_range_self i),h i⟩
  | empty => exact ⟨∅,MeasurableSpace.GenerateMeasurable.empty,Filter.EventuallyEq.rfl⟩
  | compl C _ hC =>
    obtain ⟨D,hD,hCD⟩ := hC
    refine ⟨Dᶜ,MeasurableSpace.GenerateMeasurable.compl D hD,?_⟩
    filter_upwards [hCD] with x hx
    exact congrArg Not hx
  | iUnion C _ hC =>
    choose D hD hCD using hC
    refine ⟨⋃ n,D n,MeasurableSpace.GenerateMeasurable.iUnion D hD,?_⟩
    filter_upwards [ae_all_iff.mpr hCD] with x hx
    apply propext
    simpa only [mem_iUnion] using (exists_congr (fun n=>Iff.of_eq (hx n)))

theorem absoluteMeasuredType_pullback_eq_of_eventTrace {p : X→Y} (hp : Measurable p)
    (ρ : Measure X) (hTrace : EventTrace p ρ) :
    absoluteMeasuredType (ρ.map p)=absoluteMeasuredType ρ := by
  classical
  apply le_antisymm
  · obtain ⟨S,⟨hSm,hS⟩,he⟩ := (absoluteMeasuredType_min ρ).1
    choose B hBm hB using fun s : S=>hTrace s.val (hSm s.val s.prop)
    let V := range B
    have hVm (D : Set Y) (hD : D∈V) : MeasurableSet D := by
      obtain ⟨s,rfl⟩ := hD
      exact hBm s
    have hG : AbsoluteMeasuredGenerators (ρ.map p) V := by
      refine ⟨hVm,fun A hA=>?_⟩
      obtain ⟨C,hCm,hAC⟩ := hS (p ⁻¹' A) (hp hA)
      have hC' : @MeasurableSet X (MeasurableSpace.generateFrom (range (Subtype.val : S→Set X))) C := by
        rw [show range (Subtype.val : S→Set X)=S from Subtype.range_val]
        exact hCm
      obtain ⟨D,hDm,hCD⟩ := generateFrom_bank_ae_congruence
        (Subtype.val : S→Set X) (fun s=>p ⁻¹' B s) hB C hC'
      have hEq : range (fun s=>p ⁻¹' B s)=preimage p '' V := by
        change range (preimage p ∘ B)=preimage p '' range B
        rw [range_comp]
      have hComp : @MeasurableSet X (MeasurableSpace.comap p (MeasurableSpace.generateFrom V)) D := by
        rw [MeasurableSpace.comap_generateFrom,←hEq]
        exact hDm
      obtain ⟨E,hEm,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hComp
      have hEl : MeasurableSet E := MeasurableSpace.generateFrom_le hVm E hEm
      exact ⟨E,hEm,(ae_map_iff hp.aemeasurable (hA.iff hEl)).mpr
        ((hAC.trans hCD).mono (fun _ h=>Iff.of_eq h)) |>.mono (fun _ h=>propext h)⟩
    exact ((absoluteMeasuredType_min (ρ.map p)).2 ⟨V,hG,rfl⟩).trans
      (Cardinal.mk_range_le.trans_eq he)
  · obtain ⟨V,⟨hVm,hV⟩,he⟩ := (absoluteMeasuredType_min (ρ.map p)).1
    let S := preimage p '' V
    have hSm (A : Set X) (hA : A∈S) : MeasurableSet A := by
      obtain ⟨E,hE,rfl⟩ := hA
      exact hp (hVm E hE)
    have hG : AbsoluteMeasuredGenerators ρ S := by
      refine ⟨hSm,fun A hA=>?_⟩
      obtain ⟨D,hD,hAD⟩ := hTrace A hA
      obtain ⟨E,hEm,hDE⟩ := hV D hD
      have hAE : (p ⁻¹' D : Set X)=ᵐ[ρ] p ⁻¹' E := by
        filter_upwards [ae_of_ae_map hp.aemeasurable hDE] with x hx
        exact hx
      refine ⟨p ⁻¹' E,?_,hAD.trans hAE⟩
      change @MeasurableSet X (MeasurableSpace.generateFrom (preimage p '' V)) (p ⁻¹' E)
      rw [←MeasurableSpace.comap_generateFrom]
      exact MeasurableSpace.measurableSet_comap.mpr ⟨E,hEm,rfl⟩
    exact ((absoluteMeasuredType_min ρ).2 ⟨S,hG,rfl⟩).trans (Cardinal.mk_image_le.trans_eq he)

theorem absoluteMeasuredType_mutualAC (μ ν : Measure X) (h₁ : μ≪ν) (h₂ : ν≪μ) :
    absoluteMeasuredType μ=absoluteMeasuredType ν := by
  have hEq : absoluteMeasuredTypes μ=absoluteMeasuredTypes ν := by
    ext k
    constructor
    · rintro ⟨S,⟨hS,h⟩,he⟩
      exact ⟨S,⟨hS,fun E hE=>by obtain ⟨B,hB,hEB⟩:=h E hE; exact ⟨B,hB,h₂.ae_le hEB⟩⟩,he⟩
    · rintro ⟨S,⟨hS,h⟩,he⟩
      exact ⟨S,⟨hS,fun E hE=>by obtain ⟨B,hB,hEB⟩:=h E hE; exact ⟨B,hB,h₁.ae_le hEB⟩⟩,he⟩
  exact congrArg sInf hEq

#print axioms generateFrom_bank_ae_congruence
#print axioms absoluteMeasuredType_pullback_eq_of_eventTrace
#print axioms absoluteMeasuredType_mutualAC
end AbsoluteMaharamTypesViaEventTrace
section AbsoluteHomogeneityViaEventTrace
universe u
variable {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]

@[expose] def AbsoluteHomogeneousLaw (μ : Measure X) (κ : Cardinal.{u}) : Prop :=
  μ univ≠0 ∧ ∀ D : Set X,MeasurableSet D→μ D≠0→absoluteMeasuredType (μ.restrict D)=κ

theorem absoluteMeasuredType_restrict_pullback {p : X→Y} (hp : Measurable p)
    (ρ : Measure X) (hTrace : EventTrace p ρ) {D : Set Y} (hD : MeasurableSet D) :
    absoluteMeasuredType ((ρ.map p).restrict D)=absoluteMeasuredType (ρ.restrict (p ⁻¹' D)) := by
  rw [Measure.restrict_map hp hD]
  apply absoluteMeasuredType_pullback_eq_of_eventTrace hp
  intro A hA
  obtain ⟨B,hB,hAB⟩ := hTrace A hA
  exact ⟨B,hB,hAB.filter_mono (ae_mono Measure.restrict_le_self)⟩

theorem absoluteHomogeneousLaw_map_iff_of_eventTrace {p : X→Y} (hp : Measurable p)
    (ρ : Measure X) (hTrace : EventTrace p ρ) {κ : Cardinal.{u}} :
    AbsoluteHomogeneousLaw (ρ.map p) κ ↔ AbsoluteHomogeneousLaw ρ κ := by
  have h0 : ρ.map p univ=ρ univ := by rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ]
  constructor
  · rintro ⟨h,hHom⟩
    refine ⟨h0 ▸ h,fun D hD hDPos=>?_⟩
    obtain ⟨E,hE,hDE⟩ := hTrace D hD
    have heq : ρ.restrict D=ρ.restrict (p ⁻¹' E) := Measure.restrict_congr_set hDE
    have hEPos : ρ.map p E≠0 := by
      rw [Measure.map_apply hp hE,←measure_congr hDE]
      exact hDPos
    exact heq ▸ ((absoluteMeasuredType_restrict_pullback hp ρ hTrace hE).symm.trans (hHom E hE hEPos))
  · rintro ⟨h,hHom⟩
    refine ⟨h0.symm ▸ h,fun D hD hDPos=>?_⟩
    have hn : ρ (p ⁻¹' D)≠0 := by rwa [Measure.map_apply hp hD] at hDPos
    exact (absoluteMeasuredType_restrict_pullback hp ρ hTrace hD).trans (hHom _ (hp hD) hn)

#print axioms absoluteHomogeneousLaw_map_iff_of_eventTrace
end AbsoluteHomogeneityViaEventTrace
section AbsoluteHomogeneityMaharamAndAC
universe u
variable {X : Type u} [MeasurableSpace X]
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals

theorem absolute_generator_field_eq_relative_bottom (S : Set (Set X)) :
    BankField (⊥ : MeasurableSpace X) S=MeasurableSpace.generateFrom S := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A (h|h)
    · rcases MeasurableSpace.measurableSet_bot_iff.mp h with rfl|rfl
      · exact MeasurableSpace.GenerateMeasurable.empty
      · exact @MeasurableSet.univ X (MeasurableSpace.generateFrom S)
    · exact MeasurableSpace.measurableSet_generateFrom h
  · exact MeasurableSpace.generateFrom_le (fun _ h=>MeasurableSpace.measurableSet_generateFrom (Or.inr h))

theorem absoluteMeasuredType_eq_relative_bottom (μ : Measure X) :
    absoluteMeasuredType μ=relativeMeasuredType μ (⊥ : MeasurableSpace X) univ := by
  have he : absoluteMeasuredTypes μ=relativeGeneratingTypes μ (⊥ : MeasurableSpace X) univ := by
    ext k
    constructor
    · rintro ⟨S,⟨hS,h⟩,he⟩
      refine ⟨S,⟨hS,fun A hA _=>?_⟩,he⟩
      obtain ⟨B,hBm,hAB⟩ := h A hA
      refine ⟨B,?_,?_⟩
      · rwa [absolute_generator_field_eq_relative_bottom]
      · exact hAB.mono (fun x hx=>by simpa only [univ_inter] using Iff.of_eq hx)
    · rintro ⟨S,⟨hS,h⟩,he⟩
      refine ⟨S,⟨hS,fun A hA=>?_⟩,he⟩
      obtain ⟨B,hBm,hAB⟩ := h A hA (subset_univ _)
      rw [absolute_generator_field_eq_relative_bottom] at hBm
      exact ⟨B,hBm,hAB.mono (fun x hx=>by simpa only [univ_inter] using propext hx)⟩
  exact congrArg sInf he

theorem absoluteHomogeneousLaw_iff_relative_bottom (μ : Measure X) {κ : Cardinal.{u}} :
    AbsoluteHomogeneousLaw μ κ ↔ RelativelyHomogeneous μ (⊥ : MeasurableSpace X) univ κ := by
  constructor
  · rintro ⟨hP,hT⟩
    refine ⟨MeasurableSet.univ,hP,fun D _ hD hDP=>?_⟩
    have ht := hT D hD hDP
    rwa [absoluteMeasuredType_eq_relative_bottom,
      relativeMeasuredType_restrict μ (⊥ : MeasurableSpace X) hD] at ht
  · rintro ⟨_,hP,hT⟩
    refine ⟨hP,fun D hD hDP=>?_⟩
    rw [absoluteMeasuredType_eq_relative_bottom,
      relativeMeasuredType_restrict μ (⊥ : MeasurableSpace X) hD]
    exact hT D (subset_univ _) hD hDP

theorem absoluteHomogeneousLaw_of_nonzero_ac (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {κ : Cardinal.{u}}
    (hμ : AbsoluteHomogeneousLaw μ κ) (hAC : ν≪μ) (hP : ν univ≠0) :
    AbsoluteHomogeneousLaw ν κ := by
  refine ⟨hP,fun A hA hAP=>?_⟩
  let r := ν.restrict A
  have hR : r≪μ := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hAC
  obtain ⟨F,hF,hFr,hh⟩ := InvariantsUniversality.Transport.JointOptimalLaws.positive_density_carrier_controls_both
    μ r hR
  have hEq : r.restrict F=r := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hh)
  have hRF : r≪μ.restrict F := by
    rw [←hEq]
    exact hR.restrict F
  have hPF : μ F≠0 := by
    intro h
    have hz : μ.restrict F univ=0 := by simpa only [Measure.restrict_apply_univ] using h
    have H := hRF hz
    exact hAP (by simpa only [r,Measure.restrict_apply_univ] using H)
  exact (absoluteMeasuredType_mutualAC r (μ.restrict F) hRF hFr).trans (hμ.2 F hF hPF)

#print axioms absoluteMeasuredType_eq_relative_bottom
#print axioms absoluteHomogeneousLaw_iff_relative_bottom
#print axioms absoluteHomogeneousLaw_of_nonzero_ac
end AbsoluteHomogeneityMaharamAndAC
section PhysicalHomogeneousLawTransport
universe uk u
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

/-- A transported genuinely homogeneous input has a nonzero target law of
the same absolute Maharam type, before the harmless probability rescaling. -/
theorem signedAtom_actual_homogeneous_chart_transport
    {b : ℝ≥0} (hb₁ : 1≤b) (hNorm : ‖T‖≤1)
    (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖)
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular]
    {κ : Cardinal.{u}} (hμ : AbsoluteHomogeneousLaw μ κ) :
    ∃ (C : Set (X×Y)) (θ : Measure (X×Y)) (_ : IsFiniteMeasure θ),
      IsCompact C ∧ C⊆signedAtomRelation T b ∧ InjOn Prod.snd C ∧
      θ.Regular ∧ θ Cᶜ=0 ∧ (θ.map Prod.snd).Regular ∧ AbsoluteHomogeneousLaw (θ.map Prod.snd) κ ∧
      θ.map Prod.fst≤μ := by
  obtain ⟨C,θ,hFin,hC,hR,hInj,hReg,hCar,hPos,hSub,e,he,_,_⟩ :=
    signedAtom_positive_chart_measured_projection_isomorphism T hb₁ hNorm hb μ
  letI : IsFiniteMeasure θ := hFin
  letI : θ.Regular := hReg
  have hp : Measurable (Prod.fst : X×Y→X) := continuous_fst.measurable
  have hq : Measurable (Prod.snd : X×Y→Y) := continuous_snd.measurable
  have hQ := compact_single_valued_law_retains_second_eventTrace θ hC hInj hCar
  have hP : EventTrace Prod.fst θ := by
    apply (measureAlgebraPullback_surjective_iff_eventTrace hp θ).mp
    intro w
    obtain ⟨v,hv⟩ := (measureAlgebraPullback_surjective_iff_eventTrace hq θ).mpr hQ w
    obtain ⟨u,hu⟩ := e.surjective v
    refine ⟨u,?_⟩
    rw [←he,hu,hv]
  letI : IsFiniteMeasure (θ.map Prod.fst) := Measure.isFiniteMeasure_map _ _
  have hp0 : (θ.map Prod.fst) univ≠0 := by
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ]
    exact hPos.ne'
  have hMP := absoluteHomogeneousLaw_of_nonzero_ac μ (θ.map Prod.fst) hμ hSub.absolutelyContinuous hp0
  have hWhole := (absoluteHomogeneousLaw_map_iff_of_eventTrace hp θ hP).mp hMP
  have hMQ := (absoluteHomogeneousLaw_map_iff_of_eventTrace hq θ hQ).mpr hWhole
  letI : IsFiniteMeasure (θ.map Prod.snd) := Measure.isFiniteMeasure_map _ _
  letI : (θ.map Prod.snd).InnerRegular := Measure.InnerRegular.map_of_continuous continuous_snd
  exact ⟨C,θ,inferInstance,hC,hR,hInj,hReg,hCar,inferInstance,hMQ,hSub⟩

theorem signedAtom_homogeneous_probability_banks_countable_overlap
    {J : Type u} {b : ℝ≥0} (hb₁ : 1≤b) (hNorm : ‖T‖≤1)
    (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖)
    (μ : J→Measure X) (hPr : ∀ j,IsProbabilityMeasure (μ j)) (hReg : ∀ j,(μ j).Regular)
    {κ : Cardinal.{u}} (hHom : ∀ j,AbsoluteHomogeneousLaw (μ j) κ)
    (hSep : Pairwise (fun i j=>μ i ⟂ₘ μ j)) :
    ∃ ν : J→Measure Y,
      (∀ j,IsProbabilityMeasure (ν j) ∧ (ν j).Regular ∧ AbsoluteHomogeneousLaw (ν j) κ) ∧
      ∀ (τ : Measure Y) [IsFiniteMeasure τ] [τ.Regular],
        {j | ¬ν j ⟂ₘ τ}.Countable := by
  classical
  letI (j : J) : IsProbabilityMeasure (μ j) := hPr j
  letI (j : J) : (μ j).Regular := hReg j
  have H (j : J) : ∃ (C : Set (X×Y)) (θ : Measure (X×Y)),
      IsFiniteMeasure θ ∧ IsCompact C ∧ C⊆signedAtomRelation T b ∧
      θ.Regular ∧ θ Cᶜ=0 ∧ (θ.map Prod.snd).Regular ∧ AbsoluteHomogeneousLaw (θ.map Prod.snd) κ ∧
      θ.map Prod.fst≤μ j := by
    obtain ⟨C,θ,hF,hC,hR,_,hReg,hCar,hQr,hQh,hP⟩ :=
      signedAtom_actual_homogeneous_chart_transport T hb₁ hNorm hb (μ j) (hHom j)
    exact ⟨C,θ,hF,hC,hR,hReg,hCar,hQr,hQh,hP⟩
  choose C θ hθF hC hR hθR hCar hQr hQh hP using H
  letI (j : J) : IsFiniteMeasure (θ j) := hθF j
  let Q (j : J) := (θ j).map Prod.snd
  letI (j : J) : IsFiniteMeasure (Q j) := Measure.isFiniteMeasure_map _ _
  letI (j : J) : (Q j).Regular := hQr j
  let ν (j : J) := (Q j univ)⁻¹ • Q j
  have hPrν (j : J) : IsProbabilityMeasure (ν j) := ⟨by
    change ((Q j univ)⁻¹ • Q j) univ=1
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hQh j).1 (measure_ne_top _ _)⟩
  letI (j : J) : IsProbabilityMeasure (ν j) := hPrν j
  have hac (j : J) : ν j≪Q j := fun E h=>by simp [ν,Measure.smul_apply,h]
  have hH j : AbsoluteHomogeneousLaw (ν j) κ :=
    absoluteHomogeneousLaw_of_nonzero_ac (Q j) (ν j) (hQh j) (hac j) (by simp)
  letI (j : J) : (ν j).InnerRegular := by dsimp only [ν]; infer_instance
  letI (j : J) : (ν j).Regular := inferInstance
  refine ⟨ν,fun j=>⟨inferInstance,inferInstance,hH j⟩,?_⟩
  intro τ hτ hτR
  have H := signedAtom_retained_chart_bank_countable_overlap T (zero_lt_one.trans_le hb₁)
    μ hSep C θ hθF hθR (fun j=>⟨hC j,hR j,hCar j⟩) hP τ
  apply H.mono
  intro j hj hh
  exact hj (hh.mono_ac (hac j) Measure.AbsolutelyContinuous.rfl)

#print axioms signedAtom_actual_homogeneous_chart_transport
#print axioms signedAtom_homogeneous_probability_banks_countable_overlap
end PhysicalHomogeneousLawTransport
section NormalizedAbsoluteMaharamMultiplicities
universe u
variable {X : Type u} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]

@[expose] def absoluteHomogeneousRadonClass (X : Type u) [MeasurableSpace X] [TopologicalSpace X]
    (κ : Cardinal.{u}) : Set (Measure X) :=
  {μ | IsProbabilityMeasure μ ∧ μ.Regular ∧ AbsoluteHomogeneousLaw μ κ}

@[expose] def absoluteSingularRadonBanks (X : Type u) [MeasurableSpace X] [TopologicalSpace X]
    (κ : Cardinal.{u}) : Set (Set (Measure X)) :=
  {S | S⊆absoluteHomogeneousRadonClass X κ ∧ S.Pairwise (fun a b=>a ⟂ₘ b)}

@[expose] def normalizedMaharamMultiplicity (c : Cardinal.{u}) : Cardinal.{u} :=
  if c=0 then 0 else if c≤Cardinal.aleph0 then 1 else c

@[expose] def absoluteRadonMaharamMultiplicity (X : Type u) [MeasurableSpace X] [TopologicalSpace X]
    (κ : Cardinal.{u}) : Cardinal.{u} :=
  sSup ((fun S : Set (Measure X)=>normalizedMaharamMultiplicity (Cardinal.mk ↥S)) ''
    absoluteSingularRadonBanks X κ)

theorem absoluteSingularRadon_bank_maximal_exists (κ : Cardinal.{u}) :
    ∃ S, Maximal (·∈absoluteSingularRadonBanks X κ) S := by
  apply zorn_subset
  intro c hc hChain
  refine ⟨⋃₀ c,⟨?_,?_⟩,fun S hS=>subset_sUnion_of_mem hS⟩
  · rintro z ⟨S,hS,hz⟩
    exact (hc hS).1 hz
  · rintro μ ⟨S,hS,hμ⟩ ν ⟨V,hV,hν⟩ hne
    rcases hChain.total hS hV with h|h
    · exact (hc hV).2 (h hμ) hν hne
    · exact (hc hS).2 hμ (h hν) hne

theorem maximal_absoluteSingularRadon_bank_detects
    {κ : Cardinal.{u}} {S : Set (Measure X)} (hS : Maximal (·∈absoluteSingularRadonBanks X κ) S)
    {μ : Measure X} (hμ : μ∈absoluteHomogeneousRadonClass X κ) :
    ∃ ν : S,¬μ ⟂ₘ ν.val := by
  classical
  by_contra! H
  have hi : insert μ S∈absoluteSingularRadonBanks X κ := by
    refine ⟨insert_subset hμ hS.prop.1,?_⟩
    intro a ha b hb hab
    rcases mem_insert_iff.mp ha with rfl|ha'
    · rcases mem_insert_iff.mp hb with rfl|hb'
      · exact False.elim (hab rfl)
      · exact H ⟨b,hb'⟩
    · rcases mem_insert_iff.mp hb with rfl|hb'
      · exact (H ⟨a,ha'⟩).symm
      · exact hS.prop.2 ha' hb' hab
  have hSub := (maximal_subset_iff'.mp hS).2 hi (subset_insert μ S)
  have hμS : μ∈S := hSub (mem_insert μ S)
  have hz := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (Measure.AbsolutelyContinuous.rfl (μ:=μ)) (H ⟨μ,hμS⟩)
  exact hμ.2.2.1 (by rw [hz,Measure.coe_zero,Pi.zero_apply])

theorem normalized_multiplicity_le_of_countable_fibres {I J : Type u} (f : I→J)
    (hf : ∀ j, {i | f i=j}.Countable) :
    normalizedMaharamMultiplicity (Cardinal.mk I)≤normalizedMaharamMultiplicity (Cardinal.mk J) := by
  classical
  by_cases hJ : IsEmpty J
  · letI := hJ
    letI : IsEmpty I := ⟨fun x=>isEmptyElim (f x)⟩
    simp [normalizedMaharamMultiplicity]
  letI : Nonempty J := not_isEmpty_iff.mp hJ
  let P (y : J) : Set I := {x | f x=y}
  have hSlot (y : J) : Nonempty (P y ↪ ℕ) := by
    letI : Countable ↥(P y) := (hf y).to_subtype
    obtain ⟨g,hg⟩ := Countable.exists_injective_nat ↥(P y)
    exact ⟨⟨g,hg⟩⟩
  let slot (y : J) := Classical.choice (hSlot y)
  let j₀ : I ↪ (Σ y : J,P y) :=
    ⟨fun x=>⟨f x,⟨x,rfl⟩⟩,fun x y h=>congrArg (fun u : (Σ y : J,P y)=>u.2.val) h⟩
  let j₁ : (Σ y : J,P y) ↪ (Σ _ : J,ℕ) := Function.Embedding.sigmaMap (Function.Embedding.refl J) slot
  let i : I ↪ (J×ℕ) := j₀.trans (j₁.trans (Equiv.sigmaEquivProd J ℕ).toEmbedding)
  have hCard : Cardinal.mk I≤Cardinal.mk (J×ℕ) := Cardinal.mk_le_of_injective i.injective
  have hj0 : Cardinal.mk J≠0 := Cardinal.mk_ne_zero _
  by_cases hJc : Cardinal.mk J≤Cardinal.aleph0
  · letI : Countable J := Cardinal.mk_le_aleph0_iff.mp hJc
    have hIc : Cardinal.mk I≤Cardinal.aleph0 := hCard.trans
      (Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable (J×ℕ)))
    simp only [normalizedMaharamMultiplicity,hj0,ite_false,hJc,ite_true,hIc]
    split <;> simp
  · letI : Uncountable J := Cardinal.aleph0_lt_mk_iff.mp (not_le.mp hJc)
    have hj : Cardinal.mk (J×ℕ)=Cardinal.mk J := by
      rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero,Cardinal.mk_mul_aleph0_eq]
    simp only [normalizedMaharamMultiplicity,hj0,ite_false,hJc]
    split
    · exact zero_le
    · split
      · exact Cardinal.one_le_iff_ne_zero.mpr hj0
      · exact hCard.trans_eq hj

theorem normalized_radon_bank_cardinality_le_maximal {κ : Cardinal.{u}}
    {A S : Set (Measure X)} (hA : A∈absoluteSingularRadonBanks X κ)
    (hS : Maximal (·∈absoluteSingularRadonBanks X κ) S) :
    normalizedMaharamMultiplicity (Cardinal.mk ↥A)≤normalizedMaharamMultiplicity (Cardinal.mk ↥S) := by
  classical
  choose j hj using fun a : A=>maximal_absoluteSingularRadon_bank_detects hS (hA.1 a.prop)
  apply normalized_multiplicity_le_of_countable_fibres j
  intro v
  letI : IsProbabilityMeasure v.val := (hS.prop.1 v.prop).1
  have hSep : Pairwise (fun a b : A=>a.val ⟂ₘ b.val) := fun a b h=>
    hA.2 a.prop b.prop (fun hh=>h (Subtype.ext hh))
  have hCount := finite_test_nonsingular_to_countably_many_singular_laws v.val
    (Subtype.val : A→Measure X) hSep
  exact hCount.mono (fun a ha=>by
    change j a=v at ha
    rw [←ha]
    exact hj a)

theorem absoluteRadonMaharamMultiplicity_eq_maximal_bank {κ : Cardinal.{u}} {S : Set (Measure X)}
    (hS : Maximal (·∈absoluteSingularRadonBanks X κ) S) :
    absoluteRadonMaharamMultiplicity X κ=normalizedMaharamMultiplicity (Cardinal.mk ↥S) := by
  have hBound : ∀ r∈((fun A : Set (Measure X)=>normalizedMaharamMultiplicity (Cardinal.mk ↥A)) ''
      absoluteSingularRadonBanks X κ),r≤normalizedMaharamMultiplicity (Cardinal.mk ↥S) := by
    rintro _ ⟨A,hA,rfl⟩
    exact normalized_radon_bank_cardinality_le_maximal hA hS
  have hMem : normalizedMaharamMultiplicity (Cardinal.mk ↥S)∈
      ((fun A : Set (Measure X)=>normalizedMaharamMultiplicity (Cardinal.mk ↥A)) ''
        absoluteSingularRadonBanks X κ) := mem_image_of_mem _ hS.prop
  exact le_antisymm (csSup_le ⟨_,hMem⟩ hBound) (le_csSup ⟨_,hBound⟩ hMem)

#print axioms absoluteSingularRadon_bank_maximal_exists
#print axioms absoluteRadonMaharamMultiplicity_eq_maximal_bank
end NormalizedAbsoluteMaharamMultiplicities

section NormalizedMaharamTransport
universe u
variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
  {𝕜 : Type*} [RCLike 𝕜]

theorem compact_banach_contractive_embedding_absolute_maharam_multiplicity
    (T : C(X,𝕜) →L[𝕜] C(Y,𝕜)) {b : ℝ≥0} (hb₁ : 1≤b) (hNorm : ‖T‖≤1)
    (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖)
    (κ : Cardinal.{u}) : absoluteRadonMaharamMultiplicity X κ ≤
      absoluteRadonMaharamMultiplicity Y κ := by
  classical
  obtain ⟨S,hS⟩ := absoluteSingularRadon_bank_maximal_exists (X:=Y) κ
  rw [absoluteRadonMaharamMultiplicity_eq_maximal_bank hS]
  unfold absoluteRadonMaharamMultiplicity
  apply csSup_le
  · refine ⟨_,∅,⟨empty_subset _,?_⟩,rfl⟩
    exact Set.pairwise_empty _ 
  rintro _ ⟨A,hA,rfl⟩
  let μ (a : A) : Measure X := a.val
  have hSep : Pairwise (fun a b : A=>μ a ⟂ₘ μ b) := fun a b h=>
    hA.2 a.prop b.prop (fun hh=>h (Subtype.ext hh))
  obtain ⟨ν,hν,hCount⟩ := signedAtom_homogeneous_probability_banks_countable_overlap T hb₁ hNorm hb μ
    (fun a=>(hA.1 a.prop).1) (fun a=>(hA.1 a.prop).2.1) (fun a=>(hA.1 a.prop).2.2) hSep
  choose j hj using fun a : A=>maximal_absoluteSingularRadon_bank_detects hS (hν a)
  apply normalized_multiplicity_le_of_countable_fibres j
  intro v
  letI : IsProbabilityMeasure v.val := (hS.prop.1 v.prop).1
  letI : v.val.Regular := (hS.prop.1 v.prop).2.1
  apply (hCount v.val).mono
  intro a ha
  change j a=v at ha
  rw [←ha]
  exact hj a


theorem compact_banach_isomorphic_embedding_absolute_maharam_multiplicity
    (T : C(X,𝕜) →L[𝕜] C(Y,𝕜)) (b : ℝ≥0)
    (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖)
    (κ : Cardinal.{u}) : absoluteRadonMaharamMultiplicity X κ ≤
      absoluteRadonMaharamMultiplicity Y κ := by
  let r : ℝ := ‖T‖+1
  have hr : 0<r := by dsimp [r]; positivity
  let S : C(X,𝕜) →L[𝕜] C(Y,𝕜) := (((r⁻¹:ℝ):𝕜)) • T
  let c : ℝ≥0 := max 1 ((b:ℝ)*r).toNNReal
  have hc₀ : 1≤c := le_max_left _ _
  have hSNorm : ‖S‖≤1 := by
    change ‖(((r⁻¹:ℝ):𝕜)) • T‖≤1
    rw [norm_smul,RCLike.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    rw [←div_eq_inv_mul,div_le_one hr]
    dsimp [r]
    linarith
  have hc (f : C(X,𝕜)) : ‖f‖≤(c:ℝ)*‖S f‖ := by
    have hB : (b:ℝ)*r≤(c:ℝ) := by
      have H : ((b:ℝ)*r).toNNReal≤c := le_max_right _ _
      exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast H)
    have hEq : ‖S f‖=r⁻¹*‖T f‖ := by
      change ‖(((r⁻¹:ℝ):𝕜)) • T f‖=_
      rw [norm_smul,RCLike.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      ‖f‖≤(b:ℝ)*‖T f‖ := hb f
      _=((b:ℝ)*r)*‖S f‖ := by rw [hEq]; field_simp
      _≤(c:ℝ)*‖S f‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  exact compact_banach_contractive_embedding_absolute_maharam_multiplicity S hc₀ hSNorm hc κ

#print axioms compact_banach_isomorphic_embedding_absolute_maharam_multiplicity
#print axioms compact_banach_contractive_embedding_absolute_maharam_multiplicity
end NormalizedMaharamTransport
end
end InvariantsAndUniversality.MeasureGeometry
