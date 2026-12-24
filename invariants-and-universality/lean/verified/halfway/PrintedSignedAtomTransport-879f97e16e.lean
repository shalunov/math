module
public import PrintedSignedAtomCompactSingleValuedChart
public import PrintedCorsonBanachEmbeddingExclusion
import all PrintedCorsonBanachEmbeddingExclusion
public import PrintedCompactRadonKernel
import all PrintedCompactRadonKernel
public import MeasureGeometry
import all MeasureGeometry
public import Mathlib.Data.Set.Card
public section
open MeasureTheory Set Function Topology Filter
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000
section ActualCompactCarrierTracePasting
universe uw ux
variable {W : Type uw} [TopologicalSpace W] [CompactSpace W] [T2Space W]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace X] [BorelSpace X]

/-- Retain the whole event trace over the actual compact image, after
lifting along the literal projection and inserting into the ambient space. -/
theorem compact_carrier_extreme_lift_ambient_eventTrace
    (p : C(W,X)) (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    {A : Set W} (hA : IsCompact A) (hFull : μ (p '' A)ᶜ=0) :
    ∃ ζ : Measure W, IsFiniteMeasure ζ ∧ ζ.Regular ∧ ζ.map p=μ ∧ ζ Aᶜ=0 ∧ EventTrace p ζ := by
  let V := p '' A
  have hV : IsCompact V := hA.image p.continuous
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  letI : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let i : A→W := Subtype.val
  let j : V→X := Subtype.val
  let p₀ : C(A,V) := ⟨fun x=>⟨p x.val,mem_image_of_mem _ x.prop⟩,
    (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hp₀ : Surjective p₀ := by
    rintro ⟨x,hx⟩
    obtain ⟨a,ha,rfl⟩ := hx
    exact ⟨⟨a,ha⟩,rfl⟩
  let μ₀ := μ.comap j
  obtain ⟨hμ₀,hμ₀r⟩ := finiteRadon_comap_closedEmbedding μ hV.isClosed.isClosedEmbedding_subtypeVal
  letI : IsFiniteMeasure μ₀ := hμ₀
  letI : μ₀.Regular := hμ₀r
  have hμMap : μ₀.map j=μ := by
    rw [map_comap_subtype_coe hV.measurableSet]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hFull)
  obtain ⟨ν,hν,hνr,hνm,_,e,he,_,_⟩ := compactRadon_extreme_lift_retains_measureAlgebra p₀ hp₀ μ₀
  letI : IsFiniteMeasure ν := hν
  letI : ν.Regular := hνr
  let ζ := ν.map i
  letI : IsFiniteMeasure ζ := Measure.isFiniteMeasure_map _ _
  letI : ζ.InnerRegular := Measure.InnerRegular.map_of_continuous continuous_subtype_val
  letI : ζ.Regular := inferInstance
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hA.measurableSet
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hV.measurableSet
  have hmap : ζ.map p=μ := by
    change (ν.map i).map p=μ
    rw [Measure.map_map p.continuous.measurable hi.measurable]
    change ν.map (j ∘ p₀)=μ
    rw [←Measure.map_map hj.measurable p₀.continuous.measurable,hνm,hμMap]
  have hζA : ζ Aᶜ=0 := by
    change ν.map i Aᶜ=0
    rw [Measure.map_apply hi.measurable hA.measurableSet.compl]
    rw [show i ⁻¹' Aᶜ=∅ from eq_empty_iff_forall_notMem.mpr (fun x hx=>hx x.prop)]
    exact measure_empty
  refine ⟨ζ,inferInstance,inferInstance,hmap,hζA,?_⟩
  have hTr : EventTrace p₀ ν := (measureAlgebraPullback_surjective_iff_eventTrace
    p₀.continuous.measurable ν).mp (fun v=>by
      obtain ⟨u,hu⟩ := e.surjective v
      exact ⟨u,(he u).symm.trans hu⟩)
  intro H hH
  obtain ⟨D,hD,hDtrace⟩ := hTr (i ⁻¹' H) (hi.measurable hH)
  refine ⟨j '' D,hj.measurableSet_image' hD,?_⟩
  apply hi.ae_map_iff.mpr
  filter_upwards [hDtrace] with s hs
  change (i s∈H)=(p (i s)∈j '' D)
  rw [show p (i s)=j (p₀ s) from rfl]
  exact hs.trans (propext (by
    change p₀ s∈D ↔ j (p₀ s)∈j '' D
    exact ⟨mem_image_of_mem _,fun ⟨a,ha,hev⟩=>hj.injective hev ▸ ha⟩))

/-- Pasting arbitrary original-event representatives over genuinely disjoint
base cells, while preserving the original full Borel compact carriers. -/
theorem compact_carriers_countable_extreme_trace_paste
    (p : C(W,X)) (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (A : ℕ→Set W) (hA : ∀ n,IsCompact (A n))
    (hFull : μ (⋃ n,p '' A n)ᶜ=0) :
    ∃ ζ : Measure W, IsFiniteMeasure ζ ∧ ζ.Regular ∧ ζ.map p=μ ∧
      ζ (⋃ n,A n)ᶜ=0 ∧ EventTrace p ζ := by
  classical
  let D := disjointed (fun n=>p '' A n)
  have hD (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun n=>(hA n).image p.continuous |>.measurableSet) n
  have hDi (n : ℕ) : D n⊆p '' A n := disjointed_subset _ n
  have hDd : Pairwise (Disjoint on D) := disjoint_disjointed _
  have hDfull : (⋃ n,D n)=(⋃ n,p '' A n) := iUnion_disjointed
  have hmu (n : ℕ) : ((μ.restrict (D n)) ((p '' A n)ᶜ))=0 := by
    have hz : (p '' A n)ᶜ∩D n=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx=>hx.1 (hDi n hx.2))
    rw [Measure.restrict_apply ((hA n).image p.continuous).measurableSet.compl,hz,measure_empty]
  have hν (n : ℕ) : ∃ ζ : Measure W,
      IsFiniteMeasure ζ ∧ ζ.Regular ∧ ζ.map p=μ.restrict (D n) ∧ ζ (A n)ᶜ=0 ∧ EventTrace p ζ := by
    letI : (μ.restrict (D n)).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    exact compact_carrier_extreme_lift_ambient_eventTrace p (μ.restrict (D n)) (hA n) (hmu n)
  choose ζ hFin hReg hMap hCar hTr using hν
  let ν := Measure.sum ζ
  have hp : Measurable p := p.continuous.measurable
  have hMarg : ν.map p=μ := by
    change (Measure.sum ζ).map p=μ
    rw [Measure.map_sum hp.aemeasurable]
    simp_rw [hMap]
    rw [←Measure.restrict_iUnion hDd hD,hDfull]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hFull)
  letI : IsFiniteMeasure ν := ⟨by
    rw [←show ν.map p univ=ν univ by simp [Measure.map_apply hp],hMarg]
    exact measure_lt_top _ _⟩
  letI (n : ℕ) : IsFiniteMeasure (ζ n) := hFin n
  letI (n : ℕ) : (ζ n).Regular := hReg n
  letI : ν.InnerRegular := by change (Measure.sum ζ).InnerRegular; infer_instance
  letI : ν.Regular := inferInstance
  let U := ⋃ n,A n
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun n=>(hA n).measurableSet)
  have hCarAll : ν Uᶜ=0 := by
    change Measure.sum ζ Uᶜ=0
    rw [Measure.sum_apply _ hU.compl]
    exact ENNReal.tsum_eq_zero.mpr (fun n=>le_antisymm
      ((measure_mono (compl_subset_compl.mpr (subset_iUnion A n))).trans_eq (hCar n)) bot_le)
  refine ⟨ν,inferInstance,inferInstance,hMarg,hCarAll,?_⟩
  intro H hH
  choose B hB hTrace using fun n=>hTr n H hH
  let E := ⋃ n,B n∩D n
  have hE : MeasurableSet E := MeasurableSet.iUnion (fun n=>(hB n).inter (hD n))
  refine ⟨E,hE,?_⟩
  apply Measure.ae_sum_iff.mpr
  intro n
  have hInside : ∀ᵐ x ∂ζ n,p x∈D n := by
    apply ae_of_ae_map hp.aemeasurable
    rw [hMap n]
    exact ae_restrict_mem (hD n)
  filter_upwards [hTrace n,hInside] with x hx hxD
  change (x∈H)=(p x∈E)
  rw [show (x∈H)=(p x∈B n) from hx]
  apply propext
  constructor
  · exact fun h=>mem_iUnion.mpr ⟨n,h,hxD⟩
  · intro h
    obtain ⟨j,hBj,hDj⟩ := mem_iUnion.mp h
    by_cases he : j=n
    · rwa [he] at hBj
    · exact False.elim (Set.disjoint_left.mp (hDd he) hDj hxD)

#print axioms compact_carrier_extreme_lift_ambient_eventTrace
#print axioms compact_carriers_countable_extreme_trace_paste
end ActualCompactCarrierTracePasting
section DiagonalAtomIntegral
universe uw ux
variable {W : Type uw} [TopologicalSpace W] [CompactSpace W] [T2Space W]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace X] [BorelSpace X]
variable (m : Measure W) [IsFiniteMeasure m] [m.Regular]
variable (K : W→Measure X) [∀ w,IsFiniteMeasure (K w)] [∀ w,(K w).Regular]

theorem radon_full_chart_atom_aemeasurable (p : C(W,X))
    {M : ℝ≥0} (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (C : ℕ→Set W) (hC : ∀ n,IsCompact (C n))
    (hFull : m (⋃ n,C n)ᶜ=0) (hK : ∀ n,RadonKernelChartContinuous (fun w : C n=>K w.val)) :
    AEMeasurable (fun w=>K w {p w}) m := by
  letI : MeasurableSpace (W×X) := borel _
  letI : BorelSpace (W×X) := ⟨rfl⟩
  let H : Set (W×X) := {z | p z.1=z.2}
  have hH : IsCompact H := (isClosed_eq (p.continuous.comp continuous_fst) continuous_snd).isCompact
  have he (w : W) : compactRadonSection H w={p w} := by
    ext x
    change p w=x ↔ x=p w
    exact eq_comm
  simpa only [he] using radon_section_aemeasurable_pieces K m hM C hC hFull hK H hH

theorem compact_chart_diagonal_lower_moving_atom_integral (p : C(W,X))
    {M : ℝ≥0} (hM : ∀ w,K w univ≤(M:ℝ≥0∞)) (hK : RadonKernelChartContinuous K)
    {c : ℝ}
    (hTest : ∀ F : CompactRadonUpperTests (compactTopologicalDiagonal X),
      c≤∫ w,(∫ x,F.val (p w,x) ∂K w) ∂m) :
    c≤∫ w,(K w).real {p w} ∂m := by
  classical
  by_cases hc : 0<c
  · letI : MeasurableSpace (W×X) := borel _
    letI : BorelSpace (W×X) := ⟨rfl⟩
    letI : MeasurableSpace (X×X) := borel _
    letI : BorelSpace (X×X) := ⟨rfl⟩
    let Γ := compactRadonChartLaw K m hM hK
    letI : Γ.Regular := compactRadonChartLaw_regular K m hM hK
    letI : IsFiniteMeasure Γ := ⟨isCompact_univ.measure_lt_top⟩
    let q : C(W×X,X×X) := ⟨fun w=>(p w.1,w.2),(p.continuous.comp continuous_fst).prodMk continuous_snd⟩
    let ν := Γ.map q
    letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
    letI : ν.InnerRegular := Measure.InnerRegular.map_of_continuous q.continuous
    letI : ν.Regular := inferInstance
    let D := compactTopologicalDiagonal X
    have hD : IsCompact D := compactTopologicalDiagonal_compact
    have hV : ENNReal.ofReal c ≤ ν D := by
      rw [compactRadonIntegral_upperTests ν D hD]
      apply le_iInf
      intro F
      rw [integral_map q.continuous.measurable.aemeasurable F.val.continuous.aestronglyMeasurable]
      change ENNReal.ofReal c≤ENNReal.ofReal (∫ z,F.val.comp q z ∂Γ)
      rw [compactRadonChartLaw_integral K m hM hK]
      exact ENNReal.ofReal_le_ofReal (hTest F)
    have hQ : IsCompact (q ⁻¹' D) := (hD.isClosed.preimage q.continuous).isCompact
    have hV' : ENNReal.ofReal c ≤ Γ (q ⁻¹' D) := by
      rwa [←Measure.map_apply q.continuous.measurable hD.measurableSet]
    have hfin : Γ (q ⁻¹' D)≠∞ := measure_ne_top _ _
    have hsection (w : W) : compactRadonSection (q ⁻¹' D) w={p w} := by
      ext x
      change p w=x ↔ x=p w
      exact eq_comm
    rw [compact_radon_chart_law_compact K m hM hK _ hQ] at hV' hfin
    simp_rw [hsection] at hV' hfin
    have hRaw : Measurable (fun w=>(K w) {p w}) := by
      have h := (compact_chart_moving_atom_upperSemi K p hK).measurable
      have hEq (w : W) : ENNReal.ofReal ((K w).real {p w})=K w {p w} :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)
      convert ENNReal.measurable_ofReal.comp h using 1
      funext w
      exact (hEq w).symm
    change c≤∫ w,((K w) {p w}).toReal ∂m
    rw [integral_toReal hRaw.aemeasurable (ae_of_all _ (fun w=>measure_lt_top _ _))]
    simpa only [ENNReal.toReal_ofReal hc.le] using ENNReal.toReal_mono hfin hV'
  · exact (not_lt.mp hc).trans (integral_nonneg (fun _=>measureReal_nonneg))

#print axioms compact_chart_diagonal_lower_moving_atom_integral
#print axioms radon_full_chart_atom_aemeasurable
end DiagonalAtomIntegral
section ActualCompactChartAtomLower
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

/-- Quantitative form of the actual diagonal restriction computation. -/
theorem compact_banach_atom_integral_on_normChart
    (μ : Measure X) [IsProbabilityMeasure μ]
    (Λ : C(X×Y,𝕜) →L[𝕜] 𝕜)
    (hΛ : ∀ F : C(X×X,𝕜),Λ (compactBanachDiagonalAction T F)=∫ x,F (x,x) ∂μ)
    {W : Set (X×Y)} (hW : IsCompact W)
    (hCont : Continuous (fun w : W=>(compactBanachVariationKernel T w.val.2).real univ)) :
    let m := realOrComplexDualModulusMeasure Λ
    1-‖T‖*m.real Wᶜ ≤ ∫ z in W,(compactBanachVariationKernel T z.2).real {z.1} ∂m := by
  classical
  let m := realOrComplexDualModulusMeasure Λ
  change 1-‖T‖*m.real Wᶜ ≤ ∫ z in W,(compactBanachVariationKernel T z.2).real {z.1} ∂m
  letI : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let i : W→X×Y := Subtype.val
  let p : C(W,X) := ⟨fun w=>w.val.1,continuous_fst.comp continuous_subtype_val⟩
  let q : C(W,Y) := ⟨fun w=>w.val.2,continuous_snd.comp continuous_subtype_val⟩
  let m₀ := m.comap i
  obtain ⟨hF,hR⟩ := finiteRadon_comap_closedEmbedding m hW.isClosed.isClosedEmbedding_subtypeVal
  letI : IsFiniteMeasure m₀ := hF
  letI : m₀.Regular := hR
  let K (w : W) := compactBanachVariationKernel T (q w)
  have hK : RadonKernelChartContinuous K := compactBanachVariationKernel_chart T q hCont
  letI (w : W) : IsFiniteMeasure (K w) := by dsimp [K]; infer_instance
  letI (w : W) : (K w).Regular := by dsimp [K]; infer_instance
  have hmMap : m₀.map i=m.restrict W := by
    exact map_comap_subtype_coe hW.measurableSet m
  have hTest (F : CompactRadonUpperTests (compactTopologicalDiagonal X)) :
      (1-‖T‖*m.real Wᶜ)≤∫ w,(∫ x,F.val (p w,x) ∂K w) ∂m₀ := by
    let F𝕜 : C(X×X,𝕜) := ⟨fun z=>(F.val z:𝕜),RCLike.continuous_ofReal.comp F.val.continuous⟩
    let G := compactBanachDiagonalAction T F𝕜
    have hOne : (1:ℝ)≤∫ z,‖G z‖ ∂m := by
      have hh := realOrComplexDualModulusMeasure_controls Λ G
      have he : Λ G=1 := by
        rw [hΛ]
        have hc : (fun x : X=>F𝕜 (x,x))=1 :=
          funext (fun x=>by
            change (F.val (x,x):𝕜)=1
            rw [F.prop.2 (show (x,x)∈compactTopologicalDiagonal X from rfl)]
            simp)
        rw [hc]
        change (∫ _ : X,(1:𝕜) ∂μ)=1
        simp [integral_const]
      simpa [he] using hh
    have hG : Integrable (fun z=>‖G z‖) m :=
      G.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hTailBound : (∫ z,‖G z‖ ∂m.restrict Wᶜ)≤‖T‖*m.real Wᶜ := by
      refine (integral_mono (hG.mono_measure Measure.restrict_le_self) (integrable_const ‖T‖) ?_).trans ?_
      · intro z
        have hF𝕜 : ‖F𝕜.curry z.1‖≤1 := (ContinuousMap.norm_le _ zero_le_one).mpr
          (fun x=>by
            change ‖(F.val (z.1,x):𝕜)‖≤1
            rw [RCLike.norm_of_nonneg (F.prop.1 (z.1,x)).1]
            exact (F.prop.1 (z.1,x)).2)
        change ‖compactBanachDiagonalAction T F𝕜 (z.1,z.2)‖≤‖T‖
        rw [compactBanachDiagonalAction_apply]
        exact ((T (F𝕜.curry z.1)).norm_coe_le_norm z.2).trans
          ((T.le_opNorm (F𝕜.curry z.1)).trans (by
            simpa using mul_le_mul_of_nonneg_left hF𝕜 (norm_nonneg T)))
      · simp [integral_const,measureReal_def,Measure.restrict_apply,mul_comm]
    have hDecomp := integral_add_measure (hG.mono_measure (Measure.restrict_le_self (s:=W)))
      (hG.mono_measure (Measure.restrict_le_self (s:=Wᶜ)))
    rw [Measure.restrict_add_restrict_compl hW.measurableSet] at hDecomp
    have hHalf : (1-‖T‖*m.real Wᶜ)≤∫ z,‖G z‖ ∂m.restrict W := by linarith
    have hMapIntegral := (MeasurableEmbedding.subtype_coe hW.measurableSet).integral_map
      (μ:=m₀) (fun z=>‖G z‖)
    change (∫ z,‖G z‖ ∂m₀.map i)=∫ w,‖G (i w)‖ ∂m₀ at hMapIntegral
    rw [hmMap] at hMapIntegral
    rw [hMapIntegral] at hHalf
    refine hHalf.trans (integral_mono
      ((G.continuous.comp continuous_subtype_val).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ?_ ?_)
    · let Fg : C(W×X,ℝ) := F.val.comp ⟨fun z=>(p z.1,z.2),
          (p.continuous.comp continuous_fst).prodMk continuous_snd⟩
      exact (compact_radon_chart_continuous_integral K
        (fun w=>compactBanachVariationKernel_mass T (q w)) hK Fg).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    · intro w
      have hh := realOrComplexDualModulusMeasure_controls
        (compactBanachEvaluationDual T (q w)) (F𝕜.curry (p w))
      change ‖compactBanachDiagonalAction T F𝕜 (p w,q w)‖≤∫ x,F.val (p w,x) ∂K w
      rw [compactBanachDiagonalAction_apply]
      refine (le_of_eq (congrArg norm (compactBanachEvaluationDual_apply T (q w) (F𝕜.curry (p w)))).symm).trans
        (hh.trans_eq ?_)
      apply integral_congr_ae
      exact ae_of_all _ (fun x=>RCLike.norm_of_nonneg (F.prop.1 (p w,x)).1)
  have H := compact_chart_diagonal_lower_moving_atom_integral m₀ K p
    (fun w=>compactBanachVariationKernel_mass T (q w)) hK hTest
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hW.measurableSet
  have hm := hi.integral_map (μ:=m₀) (fun z=>(compactBanachVariationKernel T z.2).real {z.1})
  rw [hmMap] at hm
  exact H.trans_eq hm.symm

#print axioms compact_banach_atom_integral_on_normChart
end ActualCompactChartAtomLower
section GenuineLargeAtomPatch
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

/-- Use the true sharp atom threshold, not just positivity. Partial compact
charts recapture the entire diagonal mass by arbitrarily small loss. -/
theorem normalized_banach_embedding_positive_large_atom_patch
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] {b : ℝ≥0} (hb₀ : 0<b)
    (hT : Injective T) (hNorm : ‖T‖≤1) (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖) :
    ∃ A : Set (X×Y),IsCompact A ∧ A⊆signedAtomRelation T b ∧ 0<μ (Prod.fst '' A) := by
  classical
  obtain ⟨Λ,hΛ,hB⟩ := compact_banach_diagonal_hahn_banach T μ b hT hb
  let m := realOrComplexDualModulusMeasure Λ
  have hmBound : m.real univ≤(b:ℝ) := by
    have he : (∫ _ : X×Y,(1:ℝ) ∂m)=m.real univ := by simp [integral_const]
    rw [←he]
    change (∫ z,(1 : C(X×Y,ℝ)) z ∂realOrComplexDualModulusMeasure Λ)≤_
    rw [realOrComplexDualModulusMeasure_integral Λ (show 0≤(1 : C(X×Y,ℝ)) from fun _=>zero_le_one)]
    apply csSup_le (realDualTestValues_nonempty Λ (show 0≤(1 : C(X×Y,ℝ)) from fun _=>zero_le_one))
    rintro _ ⟨g,hg,rfl⟩
    have hRow (x : X) : ‖g.curry x‖≤1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr (fun y=>hg (x,y))
    have hI : (∫ x,‖g.curry x‖ ∂μ)≤1 := by
      have hh := integral_mono (μ:=μ) (g.curry.continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const (1:ℝ)) hRow
      simpa [integral_const] using hh
    exact (RCLike.re_le_norm _).trans ((hB g).trans (by
      simpa using mul_le_mul_of_nonneg_left hI b.coe_nonneg))
  let p : C(X×Y,X) := ⟨Prod.fst,continuous_fst⟩
  let K (w : X×Y) := compactBanachVariationKernel T w.2
  let a (w : X×Y) : ℝ := (K w).real {p w}
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0<ε n := by dsimp [ε]; positivity
  choose W hW hTail hCont using fun n=>compact_radon_real_lusin m
    (variation_kernel_totalScore_measurable T) (ENNReal.ofReal_pos.mpr (hε n)).ne'
  have hTailReal (n : ℕ) : m.real (W n)ᶜ<ε n := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top m _) ENNReal.ofReal_ne_top).2 (hTail n)
    simpa only [measureReal_def,ENNReal.toReal_ofReal (hε n).le] using h
  have hWFull : m (⋃ n : ℕ,W n)ᶜ=0 := by
    by_contra h
    have hpos := ENNReal.toReal_pos h (measure_ne_top m _)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hpos
    have hle : m.real (⋃ j,W j)ᶜ≤m.real (W n)ᶜ :=
      measureReal_mono (compl_subset_compl.mpr (subset_iUnion W n))
    exact (not_lt_of_ge hle) ((hTailReal n).trans hn)
  letI (z : X×Y) : IsFiniteMeasure (K z) := by dsimp only [K]; infer_instance
  letI (z : X×Y) : (K z).Regular := by dsimp only [K]; infer_instance
  let q (n : ℕ) : C(W n,Y) := ⟨fun w=>w.val.2,continuous_snd.comp continuous_subtype_val⟩
  have hK (n : ℕ) : RadonKernelChartContinuous (fun w : W n=>K w.val) := by
    have hc : Continuous (fun w : W n=>(compactBanachVariationKernel T (q n w)).real univ) := hCont n
    exact compactBanachVariationKernel_chart (W:=W n) T (q n) hc
  have hM (z : X×Y) : K z univ≤(1:ℝ≥0∞) := (compactBanachVariationKernel_mass T z.2).trans
    (show (‖T‖₊:ℝ≥0∞)≤1 from ENNReal.coe_le_coe.mpr hNorm)
  have haM : AEMeasurable a m := ENNReal.measurable_toReal.comp_aemeasurable
    (radon_full_chart_atom_aemeasurable m K p hM W hW hWFull hK)
  have ha_nonneg (z : X×Y) : 0≤a z := measureReal_nonneg
  have ha_le (z : X×Y) : a z≤1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ {p z})).trans (hM z))
    change ((K z) {p z}).toReal≤1
    simpa only [ENNReal.toReal_one] using h
  have haInt : Integrable a m := (integrable_const (1:ℝ)).mono haM.aestronglyMeasurable (ae_of_all m
    (fun z=>by simpa only [Real.norm_of_nonneg (ha_nonneg z),norm_one] using ha_le z))
  have hLower : (1:ℝ)≤∫ z,a z ∂m := by
    apply le_of_forall_pos_le_add
    intro d hd
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
    have h := compact_banach_atom_integral_on_normChart T μ Λ hΛ (hW n) (hCont n)
    change 1-‖T‖*m.real (W n)ᶜ≤∫ z in W n,a z ∂m at h
    have hWhole := integral_mono_measure (Measure.restrict_le_self (μ:=m) (s:=W n))
      (ae_of_all m ha_nonneg) haInt
    have hVal : ‖T‖*m.real (W n)ᶜ≤ m.real (W n)ᶜ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hNorm (measureReal_nonneg (μ:=m))
    have hTiny := (hTailReal n).trans hn
    linarith [h.trans hWhole]
  let R (n : ℕ) : Set (X×Y) := W n ∩ signedAtomRelation T b
  have hR (n : ℕ) : IsCompact (R n) := by
    letI : CompactSpace (W n) := isCompact_iff_compactSpace.mp (hW n)
    let p₀ : C(W n,X) := ⟨fun w=>w.val.1,continuous_fst.comp continuous_subtype_val⟩
    have hSemi := compact_chart_moving_atom_upperSemi (fun w : W n=>K w.val) p₀ (hK n)
    have hc : IsClosed {w : W n | 1/(b:ℝ)≤a w.val} := by
      have hOp := upperSemicontinuous_iff_isOpen_preimage.mp hSemi (1/(b:ℝ))
      convert hOp.isClosed_compl using 1
      ext w
      change (1/(b:ℝ)≤a w.val) ↔ ¬(a w.val<1/(b:ℝ))
      exact ⟨not_lt_of_ge, le_of_not_gt⟩
    have he : R n=Subtype.val '' {w : W n | 1/(b:ℝ)≤a w.val} := by
      ext w
      constructor
      · rintro ⟨hw,ha⟩
        exact ⟨⟨w,hw⟩,ha,rfl⟩
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.prop,hw⟩
    rw [he]
    exact hc.isCompact.image continuous_subtype_val
  have hFound : ∃ n,0<m (R n) := by
    by_contra! hNo
    have he (n : ℕ) : m (R n)=0 := le_antisymm (hNo n) bot_le
    have hNone : ∀ᵐ w ∂m,w∉⋃ n,R n := measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null he)
    have hEvery : ∀ᵐ w ∂m,w∈⋃ n,W n := ae_iff.mpr hWFull
    have hLess : ∀ᵐ w ∂m,a w<1/(b:ℝ) := by
      filter_upwards [hNone,hEvery] with w h₁ h₂
      obtain ⟨n,hn⟩ := mem_iUnion.mp h₂
      exact not_le.mp (fun h=>h₁ (mem_iUnion.mpr ⟨n,hn,h⟩))
    have hmPos : 0<m univ := by
      by_contra! H
      have hm0 : m=0 := Measure.measure_univ_eq_zero.mp (le_antisymm H bot_le)
      norm_num [hm0] at hLower
    have hPos : 0<∫ z,(1/(b:ℝ))-a z ∂m := by
      apply (integral_pos_iff_support_of_nonneg_ae (hLess.mono (fun _ h=>(sub_pos.mpr h).le))
        ((integrable_const _).sub haInt)).mpr
      have hs : m (Function.support (fun z=>(1/(b:ℝ))-a z))=m univ :=
        measure_congr (by
          filter_upwards [hLess] with z hz
          exact propext ⟨fun _=>mem_univ _,fun _=>(sub_pos.mpr hz).ne'⟩)
      rwa [hs]
    rw [integral_sub (integrable_const _) haInt,integral_const,smul_eq_mul] at hPos
    have hb' : 0<(b:ℝ) := by exact_mod_cast hb₀
    have hu : m.real univ * (1/(b:ℝ)) ≤ 1 := by
      have HH := mul_le_mul_of_nonneg_right hmBound (one_div_nonneg.mpr hb'.le)
      rw [one_div,mul_inv_cancel₀ hb'.ne'] at HH
      simpa only [one_div] using HH
    linarith
  obtain ⟨n,hn⟩ := hFound
  refine ⟨R n,hR n,inter_subset_right,?_⟩
  by_contra! hNull
  have hZ := compact_diagonal_modulus_pullback_null μ b Λ hB ((hR n).image continuous_fst)
    (le_antisymm hNull bot_le)
  exact hn.ne' (le_antisymm ((measure_mono (show R n⊆Prod.fst ⁻¹' (Prod.fst '' R n) from
    fun z hz=>mem_image_of_mem _ hz)).trans_eq hZ) bot_le)

#print axioms normalized_banach_embedding_positive_large_atom_patch
end GenuineLargeAtomPatch
section FullSignedAtomTransport
universe uk ux uy
variable {𝕜 : Type uk} [RCLike 𝕜]
variable {X : Type ux} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type uy} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (X×Y)] [BorelSpace (X×Y)]
variable (T : C(X,𝕜) →L[𝕜] C(Y,𝕜))

theorem normalized_banach_large_atom_carriers_cover_source
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] {b : ℝ≥0} (hb₀ : 0<b)
    (hT : Injective T) (hNorm : ‖T‖≤1) (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖) :
    ∃ A : ℕ→Set (X×Y),
      (∀ n,IsCompact (A n) ∧ A n⊆signedAtomRelation T b) ∧ μ (⋃ n,Prod.fst '' A n)ᶜ=0 := by
  classical
  let D := {C : Set (X×Y) // IsCompact C ∧ C⊆signedAtomRelation T b}
  obtain ⟨J,hJ,hCover⟩ := finiteMeasure_countable_essential_cover μ
    (fun j : D=>Prod.fst '' j.val) (fun j=>(j.prop.1.image continuous_fst).measurableSet)
  let U := ⋃ j : J,Prod.fst '' j.val.val
  letI : Countable J := hJ.to_subtype
  have hUM : MeasurableSet U := MeasurableSet.iUnion
    (fun j : J=>(j.val.prop.1.image continuous_fst).measurableSet)
  have hFull : μ Uᶜ=0 := by
    by_contra hNZ
    let ν := (μ Uᶜ)⁻¹ • μ.restrict Uᶜ
    letI : (μ.restrict Uᶜ).Regular := Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
    letI : IsProbabilityMeasure ν := ⟨by
      simp only [ν,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hNZ (measure_ne_top _ _)⟩
    letI : ν.InnerRegular := by dsimp only [ν]; infer_instance
    letI : ν.Regular := inferInstance
    obtain ⟨C,hC,hR,hP⟩ := normalized_banach_embedding_positive_large_atom_patch T ν hb₀ hT hNorm hb
    let j : D := ⟨C,hC,hR⟩
    have h := hCover j
    change μ (Prod.fst '' C \ U)=0 at h
    have hNull : ν (Prod.fst '' C)=0 := by
      change (μ Uᶜ)⁻¹ * (μ.restrict Uᶜ) (Prod.fst '' C)=0
      rw [Measure.restrict_apply (hC.image continuous_fst).measurableSet,←Set.sdiff_eq,h,mul_zero]
    exact hP.ne' hNull
  let j₀ : D := ⟨∅,isCompact_empty,empty_subset _⟩
  let A (n : ℕ) : Set (X×Y) := (Set.enumerateCountable hJ j₀ n).val
  have hSub : U⊆⋃ n,Prod.fst '' A n := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨n,hn⟩ := Set.subset_range_enumerate hJ j₀ j.prop
    exact mem_iUnion.mpr ⟨n,by simpa [A,hn] using hj⟩
  exact ⟨A,fun n=>(Set.enumerateCountable hJ j₀ n).prop,
    le_antisymm ((measure_mono (compl_subset_compl.mpr hSub)).trans_eq hFull) bot_le⟩

theorem normalized_banach_large_atom_fibre_bound {b : ℝ≥0}
    (hb₀ : 0<b) (hNorm : ‖T‖≤1) (y : Y) :
    {x : X | (x,y)∈signedAtomRelation T b}.encard≤
      (⌊(b:ℝ)⌋₊ : ℕ∞) := by
  classical
  let S := {x : X | (x,y)∈signedAtomRelation T b}
  let ν := compactBanachVariationKernel T y
  have hν : ν.real univ≤1 := by
    have H := ENNReal.toReal_mono ENNReal.coe_ne_top (compactBanachVariationKernel_mass T y)
    exact H.trans hNorm
  change S.encard≤(⌊(b:ℝ)⌋₊ : ℕ∞)
  by_contra! h
  have ht : ((⌊(b:ℝ)⌋₊+1 : ℕ) : ℕ∞)≤S.encard := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (ENat.add_one_le_iff (by simp)).mpr h
  obtain ⟨F,hF,hCard⟩ := Set.exists_subset_encard_eq ht
  have hFinite : F.Finite := Set.finite_of_encard_le_coe hCard.le
  let s := hFinite.toFinset
  have hsc : s.card=⌊(b:ℝ)⌋₊+1 := by
    have H := hFinite.encard_eq_coe_toFinset_card
    exact_mod_cast H.symm.trans hCard
  have hC (x : X) (hx : x∈s) : 1/(b:ℝ)≤ν.real {x} := hF (hFinite.mem_toFinset.mp hx)
  have hSum := sum_measureReal_le_measureReal_univ (μ:=ν) (s:=s) (t:=fun x=>{x})
    (fun x _=>measurableSet_singleton x)
    (fun x _ z _ hxz=>Set.disjoint_singleton.mpr hxz)
  have hLo : (s.card:ℝ)*(1/(b:ℝ)) ≤1 := by
    have hs := Finset.sum_le_sum hC
    simpa only [Finset.sum_const,nsmul_eq_mul] using hs.trans (hSum.trans hν)
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb₀
  have hReal : (s.card:ℝ)≤(b:ℝ) := by
    rw [mul_one_div] at hLo
    simpa using (div_le_iff₀ hb').mp hLo
  have hh := Nat.le_floor hReal
  omega

theorem normalized_banach_large_atom_relation_surjective
    {b : ℝ≥0} (hb₀ : 0<b) (hT : Injective T) (hNorm : ‖T‖≤1)
    (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖) :
    ∀ x : X, ∃ y : Y,(x,y)∈signedAtomRelation T b := by
  intro x
  let μ : Measure X := Measure.dirac x
  letI : IsProbabilityMeasure μ := inferInstance
  letI : μ.InnerRegular := ⟨fun A hA r hr=>by
    have hx : x∈A := by
      by_contra H
      have hz : μ A=0 := by simp [μ,Measure.dirac_apply' _ hA,H]
      exact (not_lt_of_ge (show 0≤r from bot_le)) (hz ▸ hr)
    refine ⟨{x},singleton_subset_iff.mpr hx,isCompact_singleton,?_⟩
    simpa [μ,Measure.dirac_apply' _ hA,hx] using hr⟩
  letI : μ.Regular := inferInstance
  obtain ⟨A,hA,hR,hP⟩ := normalized_banach_embedding_positive_large_atom_patch T μ hb₀ hT hNorm hb
  have hx : x∈Prod.fst '' A := by
    by_contra H
    have h : μ (Prod.fst '' A)=0 := by
      change Measure.dirac x (Prod.fst '' A)=0
      rw [Measure.dirac_apply' _ (hA.image continuous_fst).measurableSet]
      simp [H]
    exact hP.ne' h
  obtain ⟨⟨_,y⟩,hxy,rfl⟩ := hx
  exact ⟨y,hR hxy⟩

/-- Theorem 11.9.2 at the actual signed/complex variation threshold, on the
full Borel product. No global Borel status of the atom relation is needed. -/
theorem printed_signed_atom_transport {b : ℝ≥0} (hb₁ : 1≤b) (hNorm : ‖T‖≤1)
    (hb : ∀ f : C(X,𝕜),‖f‖≤(b:ℝ)*‖T f‖) :
    (∀ x : X,∃ y : Y,(x,y)∈signedAtomRelation T b) ∧
    (∀ y : Y,{x : X | (x,y)∈signedAtomRelation T b}.encard≤(⌊(b:ℝ)⌋₊ : ℕ∞)) ∧
    ∀ (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular],
      ∃ (ζ : Measure (X×Y)) (_ : IsProbabilityMeasure ζ),
        ζ.Regular ∧ ζ.map Prod.fst=μ ∧
        (∃ A : ℕ→Set (X×Y),(∀ n,IsCompact (A n) ∧ A n⊆signedAtomRelation T b) ∧
          ζ (⋃ n,A n)ᶜ=0) ∧
        ∃ e : EventMeasureAlgebra (ζ.map Prod.fst) ≃o EventMeasureAlgebra ζ,
          (∀ u,e u=measureAlgebraPullback continuous_fst.measurable ζ u) ∧
          (∀ u,(e u).1 univ=u.1 univ) ∧ (∀ u,e uᶜ=(e u)ᶜ) := by
  have hb₀ := zero_lt_one.trans_le hb₁
  have hT : Injective T := by
    intro f g hfg
    have H := hb (f-g)
    rw [map_sub,hfg,sub_self,norm_zero,mul_zero] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm H (norm_nonneg _)))
  refine ⟨normalized_banach_large_atom_relation_surjective T hb₀ hT hNorm hb,
    normalized_banach_large_atom_fibre_bound T hb₀ hNorm,?_⟩
  intro μ hP hR
  obtain ⟨A,hA,hFull⟩ := normalized_banach_large_atom_carriers_cover_source T μ hb₀ hT hNorm hb
  let p : C(X×Y,X) := ⟨Prod.fst,continuous_fst⟩
  obtain ⟨ζ,hζF,hζR,hζm,hζC,hζTr⟩ := compact_carriers_countable_extreme_trace_paste p μ A
    (fun n=>(hA n).1) hFull
  letI : IsFiniteMeasure ζ := hζF
  letI : IsProbabilityMeasure ζ := (Measure.isProbabilityMeasure_map_iff
    (continuous_fst.measurable.aemeasurable (μ:=ζ))).mp (hζm.symm ▸ hP)
  let e := measureAlgebraIso_of_eventTrace continuous_fst.measurable ζ hζTr
  exact ⟨ζ,inferInstance,hζR,hζm,⟨A,hA,hζC⟩,e,fun _=>rfl,
    measureAlgebraIso_mass continuous_fst.measurable ζ hζTr,
    measureAlgebraPullback_complement continuous_fst.measurable ζ⟩

#print axioms normalized_banach_large_atom_carriers_cover_source
#print axioms normalized_banach_large_atom_fibre_bound
#print axioms printed_signed_atom_transport
end FullSignedAtomTransport
end
end InvariantsAndUniversality.MeasureGeometry
