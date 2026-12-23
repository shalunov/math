module
public import PrintedIntrinsicMetricClassification
import all PrintedIntrinsicMetricClassification
import all MetricDecoding
import all PrintedThresholdUpperChannel
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public section
open MeasureTheory Set Filter Function ProbabilityTheory
open InvariantsAndUniversality.StatisticalExperiments InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology ProbabilityTheory
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 850000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section Markovization
variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (B : I→Measure X) (Q : I→Measure Y) [∀ i,IsFiniteMeasure (B i)]
  [∀ i,IsFiniteMeasure (Q i)]
variable (D : PositiveBandArrow B Q)
variable (hMass : ∀ (ν : Measure X) [IsFiniteMeasure ν],CountablyGeneratedAC B ν →
  D.map ν univ=ν univ)
variable (β : Measure X) [IsProbabilityMeasure β] (hβ : CountablyGeneratedAC B β)

/-- Conditional rational half-line readouts of a positive band arrow. -/
def arrowRatReadout (e : Y → ℝ) (he : Measurable e) (q : ℚ) : Measure X :=
  positiveReadoutMeasure B Q D hMass β hβ (e ⁻¹' Iic (q:ℝ))
    (he measurableSet_Iic)

theorem arrowRatReadout_le (e : Y → ℝ) (he : Measurable e) (q : ℚ) :
    arrowRatReadout B Q D hMass β hβ e he q ≤ β :=
  positiveReadoutMeasure_le B Q D hMass β hβ _ _

theorem arrowRatReadout_mono (e : Y → ℝ) (he : Measurable e) :
    Monotone (arrowRatReadout B Q D hMass β hβ e he) := by
  intro q r hqr
  apply Measure.le_iff.mpr
  intro A hA
  simp only [arrowRatReadout,positiveReadoutMeasure_apply _ _ _ _ _ _ _ _ hA]
  exact measure_mono (preimage_mono (Iic_subset_Iic.mpr (by exact_mod_cast hqr)))

theorem arrowRatReadout_mass (e : Y → ℝ) (he : Measurable e) (q : ℚ) :
    arrowRatReadout B Q D hMass β hβ e he q univ =
      (D.map β).map e (Iic (q:ℝ)) := by
  rw [arrowRatReadout,positiveReadoutMeasure_apply B Q D hMass β hβ _ _ MeasurableSet.univ,
    D.map_congr_finite (Measure.restrict_univ (μ := β)),Measure.map_apply he measurableSet_Iic]

variable (e : Y→ℝ) (he : Measurable e)
local notation "R" => arrowRatReadout B Q D hMass β hβ e he
local notation "hR" => arrowRatReadout_le B Q D hMass β hβ e he

theorem arrowRatRN_ae_mono (q r : ℚ) (h : q ≤ r) :
    (R q).rnDeriv β ≤ᵐ[β] (R r).rnDeriv β := by
  letI (s : ℚ) : IsFiniteMeasure (R s) := isFiniteMeasure_of_le _ (hR s)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite ((R q).measurable_rnDeriv β)
  intro A hA _
  rw [Measure.setLIntegral_rnDeriv (hR q).absolutelyContinuous A,
    Measure.setLIntegral_rnDeriv (hR r).absolutelyContinuous A]
  exact arrowRatReadout_mono B Q D hMass β hβ e he h A

def arrowRNGood : Set X :=
  {x | (∀ q : ℚ, (R q).rnDeriv β x ≤ 1) ∧
       Monotone (fun q : ℚ => (R q).rnDeriv β x)}

local notation "G" => arrowRNGood B Q D hMass β hβ e he

theorem arrowRNGood_measurable : MeasurableSet G := by
  change MeasurableSet ({x | ∀ q : ℚ, (R q).rnDeriv β x ≤ 1} ∩
    {x | ∀ q r : ℚ, q ≤ r → (R q).rnDeriv β x ≤ (R r).rnDeriv β x})
  simp_rw [Set.ofPred_forall]
  refine (MeasurableSet.iInter fun q => measurableSet_le ((R q).measurable_rnDeriv β) measurable_const).inter
    (MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
      measurableSet_le ((R q).measurable_rnDeriv β) ((R r).measurable_rnDeriv β))

theorem arrowRNGood_ae : ∀ᵐ x ∂β, x ∈ G := by
  have h1 : ∀ᵐ x ∂β, ∀ q : ℚ, (R q).rnDeriv β x ≤ 1 := by
    apply ae_all_iff.mpr
    exact fun q => Measure.rnDeriv_le_one_of_le (hR q)
  have h2 : ∀ᵐ x ∂β, ∀ q r : ℚ, q ≤ r → (R q).rnDeriv β x ≤ (R r).rnDeriv β x := by
    refine ae_all_iff.mpr fun q=>ae_all_iff.mpr fun r=> ?_
    by_cases h : q ≤ r
    · filter_upwards [arrowRatRN_ae_mono B Q D hMass β hβ e he q r h] with x hx _
      exact hx
    · exact ae_of_all _ fun _ hh => (h hh).elim
  filter_upwards [h1,h2] with x hx hx'
  exact ⟨hx,hx'⟩

def arrowRatDensity (q : ℚ) (x : X) : ℝ≥0∞ := by
  classical
  exact if x ∈ G then (R q).rnDeriv β x else 0

local notation "g" => arrowRatDensity B Q D hMass β hβ e he

theorem arrowRatDensity_measurable (q : ℚ) : Measurable (g q) := by
  classical
  exact ((R q).measurable_rnDeriv β).ite
    (arrowRNGood_measurable B Q D hMass β hβ e he) measurable_const

theorem arrowRatDensity_le_one (q : ℚ) (x : X) : g q x ≤ 1 := by
  classical
  unfold arrowRatDensity
  split_ifs with hx
  · exact hx.1 q
  · simp

theorem arrowRatDensity_mono : Monotone g := by
  classical
  intro q r hqr x
  unfold arrowRatDensity
  split_ifs with hx
  · exact hx.2 hqr
  · rfl

theorem arrowRatDensity_ae (q : ℚ) : g q =ᵐ[β] (R q).rnDeriv β := by
  classical
  filter_upwards [arrowRNGood_ae B Q D hMass β hβ e he] with x hx
  simp [arrowRatDensity,hx]

theorem arrowRatDensity_mass (q : ℚ) :
    ∫⁻ x, g q x ∂β = (D.map β).map e (Iic (q:ℝ)) := by
  letI : IsFiniteMeasure (R q) := isFiniteMeasure_of_le _ (hR q)
  rw [lintegral_congr_ae (arrowRatDensity_ae B Q D hMass β hβ e he q),
    Measure.lintegral_rnDeriv (hR q).absolutelyContinuous,
    arrowRatReadout_mass B Q D hMass β hβ e he]
theorem iUnion_rat_Iic : (⋃ q : ℚ, Iic (q:ℝ)) = (univ : Set ℝ) := by
  ext t
  simp only [mem_iUnion,mem_Iic,mem_univ,iff_true]
  obtain ⟨r,hr⟩ := exists_rat_gt t
  exact ⟨r,hr.le⟩

theorem iInter_rat_Iic : (⋂ q : ℚ, Iic (q:ℝ)) = (∅ : Set ℝ) := by
  ext t
  simp only [mem_iInter,mem_Iic,mem_empty_iff_false,iff_false,not_forall,not_le]
  exact exists_rat_lt t

theorem iInter_rat_Iic_above (t : ℝ) :
    (⋂ q : {q : ℚ // t < (q:ℝ)}, Iic (q.val:ℝ)) = Iic t := by
  ext s
  simp only [mem_iInter,mem_Iic]
  refine ⟨fun h => le_of_not_gt fun hs=>?_, fun h q=>h.trans q.property.le⟩
  obtain ⟨q,hq,hqs⟩ := exists_rat_btwn hs
  exact (not_le_of_gt hqs) (h ⟨q,hq⟩)

theorem ext_finite_measures_on_rat_Iic (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q : ℚ, μ (Iic (q:ℝ)) = ν (Iic (q:ℝ))) : μ=ν := by
  apply Measure.ext_of_Iic
  intro t
  let J := {q : ℚ // t < (q:ℝ)}
  have hD : Directed (· ⊇ ·) (fun q : J => Iic (q.val:ℝ)) := by
    intro i j
    exact le_total i.val j.val |>.elim
      (fun h => ⟨i,Subset.rfl,Iic_subset_Iic.mpr (by exact_mod_cast h)⟩)
      (fun h => ⟨j,Iic_subset_Iic.mpr (by exact_mod_cast h),Subset.rfl⟩)
  obtain ⟨q,hq⟩ := exists_rat_gt t
  rw [← iInter_rat_Iic_above t,
    hD.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet)
      ⟨⟨q,hq⟩,measure_ne_top _ _⟩,
    hD.measure_iInter (fun _ => measurableSet_Iic.nullMeasurableSet)
      ⟨⟨q,hq⟩,measure_ne_top _ _⟩]
  exact iInf_congr (fun q => h q.val)

theorem arrowRatDensity_stieltjesPoint_ae :
    ∀ᵐ x ∂β, IsRatStieltjesPoint (fun x q => (g q x).toReal) x := by
  let μ := (D.map β).map e
  letI : IsFiniteMeasure (D.map β) := D.finite β hβ
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hμ : μ univ = 1 := by
    rw [show μ=(D.map β).map e from rfl,Measure.map_apply he MeasurableSet.univ,
      preimage_univ,hMass _ hβ,measure_univ]
  have hβ0 : β ≠ 0 := by
    intro h
    have h' : β univ = 1 := measure_univ
    rw [h] at h'
    simp at h'
  let m (q : ℚ) := arrowRatDensity_measurable B Q D hMass β hβ e he q
  let b (q : ℚ) (x : X) := arrowRatDensity_le_one B Q D hMass β hβ e he q x
  let hm := arrowRatDensity_mono B Q D hMass β hβ e he
  have hg (q : ℚ) : (∫⁻ x, g q x ∂β) = μ (Iic (q:ℝ)) :=
    arrowRatDensity_mass B Q D hMass β hβ e he q
  have hC : Monotone (fun q : ℚ => Iic (q:ℝ)) :=
    fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast h)
  have htop : (fun x => ⨆ q : ℚ, g q x) =ᵐ[β] (fun _ => 1) := by
    apply ae_eq_of_ae_le_of_lintegral_le
    · exact ae_of_all _ fun x => iSup_le (fun q => b q x)
    · have h : (∫⁻ _ : X, 1 ∂β) = 1 := by simp
      exact ne_top_of_le_ne_top (by rw [h]; exact ENNReal.one_ne_top)
        (lintegral_mono (fun x=> iSup_le (fun q=>b q x)))
    · exact aemeasurable_const
    · rw [lintegral_iSup_directed (fun q => (m q).aemeasurable) hm.directed_le]
      simp_rw [hg]
      rw [← hC.measure_iUnion (μ := μ),iUnion_rat_Iic,hμ]
      simp
  have hbot : (fun _ : X => 0) =ᵐ[β] (fun x => ⨅ q : ℚ, g q x) := by
    apply ae_eq_of_ae_le_of_lintegral_le
    · exact ae_of_all _ fun _ => bot_le
    · simp
    · exact (Measurable.iInf m).aemeasurable
    · rw [lintegral_iInf_directed_of_measurable hβ0 m
        (fun q=>by rw [hg]; exact measure_ne_top _ _) hm.directed_ge]
      simp_rw [hg]
      rw [← hC.measure_iInter (μ := μ) (fun _ => measurableSet_Iic.nullMeasurableSet)
        ⟨0,measure_ne_top _ _⟩,iInter_rat_Iic]
      simp
  have hright : ∀ᵐ x ∂β, ∀ q : ℚ, g q x = ⨅ r : Ioi q, g r.val x := by
    apply ae_all_iff.mpr
    intro q
    have hx (r : Ioi q) : (q:ℝ) < (r.val:ℝ) := by exact_mod_cast r.property
    have hXR : (⋂ r : Ioi q, Iic (r.val:ℝ)) = Iic (q:ℝ) := by
      ext s
      simp only [mem_iInter,mem_Iic]
      refine ⟨fun h => le_of_not_gt fun hs=>?_, fun h r=>h.trans (hx r).le⟩
      obtain ⟨r,hr,hrs⟩ := exists_rat_btwn hs
      exact (not_le_of_gt hrs) (h ⟨r, by exact_mod_cast hr⟩)
    obtain ⟨r,hr⟩ := exists_gt q
    have hD : Directed (· ⊇ ·) (fun r : Ioi q => Iic (r.val:ℝ)) := by
      intro a c
      exact le_total a.val c.val |>.elim
        (fun h=>⟨a,Subset.rfl,hC h⟩) (fun h=>⟨c,hC h,Subset.rfl⟩)
    apply ae_eq_of_ae_le_of_lintegral_le
    · exact ae_of_all _ fun x => le_iInf (fun r => hm r.property.le x)
    · rw [hg]; exact measure_ne_top _ _
    · exact (Measurable.iInf (fun r : Ioi q => m r.val)).aemeasurable
    · rw [lintegral_iInf_directed_of_measurable hβ0 (fun r : Ioi q => m r.val)
        (fun r=>by rw [hg]; exact measure_ne_top _ _) (by
          intro a c
          exact le_total a.val c.val |>.elim
            (fun h => ⟨a,le_rfl,hm h⟩) (fun h=>⟨c,hm h,le_rfl⟩))]
      simp_rw [hg]
      rw [← hD.measure_iInter (fun _=>measurableSet_Iic.nullMeasurableSet)
        ⟨⟨r,hr⟩,measure_ne_top _ _⟩,hXR]
  filter_upwards [htop,hbot,hright] with x htopx hbotx hrx
  have hfinite (q : ℚ) : g q x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (b q x)
  have hmon : Monotone (fun q : ℚ => (g q x).toReal) :=
    fun q r h => ENNReal.toReal_mono (hfinite r) (hm h x)
  have hbA : BddAbove (range (fun q : ℚ => (g q x).toReal)) :=
    ⟨1,forall_mem_range.mpr fun q=> by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (b q x)⟩
  have hbB : BddBelow (range (fun q : ℚ => (g q x).toReal)) :=
    ⟨0,forall_mem_range.mpr fun _=>ENNReal.toReal_nonneg⟩
  have hT := tendsto_atTop_ciSup hmon hbA
  have hB := tendsto_atBot_ciInf hmon hbB
  refine ⟨hmon,?_,?_,fun q=> ?_⟩
  · rw [← ENNReal.toReal_iSup hfinite,show (⨆ q : ℚ, g q x)=1 from htopx,
      ENNReal.toReal_one] at hT
    exact hT
  · rw [← ENNReal.toReal_iInf hfinite,← show (0:ℝ≥0∞)=(⨅ q : ℚ,g q x) from hbotx,
      ENNReal.toReal_zero] at hB
    exact hB
  · rw [← ENNReal.toReal_iInf (fun (r : Ioi q) => hfinite r.val),← hrx q]
theorem arrowRatCDF_measurable :
    Measurable (fun x q => (g q x).toReal) :=
  measurable_pi_iff.mpr fun q => (arrowRatDensity_measurable B Q D hMass β hβ e he q).ennreal_toReal

/-- The physical real-output kernel made from the countably many RN readouts. -/
def arrowRealKernel : Kernel X ℝ :=
  ⟨fun x => (stieltjesOfMeasurableRat _ (arrowRatCDF_measurable B Q D hMass β hβ e he) x).measure,
    measurable_measure_stieltjesOfMeasurableRat _⟩

local notation "Kᵣ" => arrowRealKernel B Q D hMass β hβ e he

instance arrowRealKernel_isMarkov : IsMarkovKernel Kᵣ :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure
    (stieltjesOfMeasurableRat _ (arrowRatCDF_measurable B Q D hMass β hβ e he) _).measure)⟩

theorem arrowRealKernel_ratIic (q : ℚ) :
    (fun x => Kᵣ x (Iic (q:ℝ))) =ᵐ[β] (R q).rnDeriv β := by
  apply EventuallyEq.trans _ (arrowRatDensity_ae B Q D hMass β hβ e he q)
  filter_upwards [arrowRatDensity_stieltjesPoint_ae B Q D hMass β hβ e he] with x hx
  let hf := arrowRatCDF_measurable B Q D hMass β hβ e he
  change (stieltjesOfMeasurableRat _ hf x).measure (Iic (q:ℝ))=g q x
  rw [measure_stieltjesOfMeasurableRat_Iic, stieltjesOfMeasurableRat_eq,
    toRatCDF_of_isRatStieltjesPoint hx, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (arrowRatDensity_le_one B Q D hMass β hβ e he q x)

theorem arrowRealKernel_represents (ν : Measure X) [IsFiniteMeasure ν] (hν : ν ≪ β) :
    Kᵣ ∘ₘ ν = (D.map ν).map e := by
  let hν' : CountablyGeneratedAC B ν :=
    ⟨hβ.choose,hβ.choose_spec.1,hν.trans hβ.choose_spec.2⟩
  letI := D.finite ν hν'
  apply ext_finite_measures_on_rat_Iic
  intro q
  let f := ν.rnDeriv β
  have hf : Measurable f := ν.measurable_rnDeriv β
  let S := e ⁻¹' Iic (q:ℝ)
  have hS : MeasurableSet S := he measurableSet_Iic
  letI : IsFiniteMeasure (R q) := isFiniteMeasure_of_le _ (hR q)
  letI : IsFiniteMeasure (β.withDensity f) := by
    rw [show β.withDensity f=ν from Measure.withDensity_rnDeriv_eq ν β hν]
    infer_instance
  rw [Measure.bind_apply measurableSet_Iic ((arrowRealKernel B Q D hMass β hβ e he).aemeasurable),Measure.map_apply he measurableSet_Iic,
    lintegral_congr_ae (hν (arrowRealKernel_ratIic B Q D hMass β hβ e he q))]
  have hdf : D.map (β.withDensity f)=D.map ν :=
    D.map_congr_finite (Measure.withDensity_rnDeriv_eq ν β hν)
  calc
    ∫⁻ x, (R q).rnDeriv β x ∂ν =
      ∫⁻ x,f x*(R q).rnDeriv β x ∂β := by
        change (∫⁻ x,(R q).rnDeriv β x ∂ν) =
          ∫⁻ x,(f * (R q).rnDeriv β) x ∂β
        exact (congrArg (fun a : Measure X => ∫⁻ x,(R q).rnDeriv β x ∂a)
          (Measure.withDensity_rnDeriv_eq ν β hν).symm).trans
          (lintegral_withDensity_eq_lintegral_mul β hf ((R q).measurable_rnDeriv β))
    _ = ∫⁻ x,f x ∂R q := by
      simpa [mul_comm] using (lintegral_rnDeriv_mul (hR q).absolutelyContinuous hf.aemeasurable)
    _ = D.map ν S := by
      exact (positiveReadoutMeasure_lintegral B Q D hMass β hβ hf _ hS).symm.trans
        (congrArg (fun a : Measure Y=>a S) hdf)

variable [StandardBorelSpace Y] [Nonempty Y]
include hMass hβ

/-- A positive mass-preserving band map on a principal input band is
represented by one genuine Markov kernel, on every dominated input law. -/
theorem positiveBandArrow_has_markov_kernel :
    ∃ k : Kernel X Y, IsMarkovKernel k ∧
      ∀ (ν : Measure X) [IsFiniteMeasure ν], ν ≪ β → k ∘ₘ ν = D.map ν := by
  let e := embeddingReal Y
  let he := measurableEmbedding_embeddingReal Y
  let η := arrowRealKernel B Q D hMass β hβ e he.measurable
  let k := Kernel.borelMarkovFromReal Y η
  letI : IsMarkovKernel η := arrowRealKernel_isMarkov B Q D hMass β hβ e he.measurable
  letI : IsMarkovKernel k := inferInstanceAs (IsMarkovKernel (Kernel.borelMarkovFromReal Y η))
  have hnull : (η ∘ₘ β) (range e)ᶜ = 0 := by
    rw [arrowRealKernel_represents B Q D hMass β hβ e he.measurable β
        Measure.AbsolutelyContinuous.rfl,
      Measure.map_apply he.measurable he.measurableSet_range.compl]
    simp [preimage_compl,Set.preimage_range]
  have h0 : ∀ᵐ x ∂β, η x (range e)ᶜ = 0 := by
    have hm := Kernel.measurable_coe η he.measurableSet_range.compl
    apply (lintegral_eq_zero_iff hm).mp
    rw [← Measure.bind_apply he.measurableSet_range.compl η.aemeasurable]
    exact hnull
  refine ⟨k,inferInstance,fun ν _ hν=> ?_⟩
  ext1 E hE
  have hIm := he.measurableSet_image.mpr hE
  have hId : (fun x => k x E) =ᵐ[ν] (fun x => η x (e '' E)) := by
    filter_upwards [hν h0] with x hx
    change (Kernel.borelMarkovFromReal Y η) x E=_
    rw [Kernel.borelMarkovFromReal_apply' Y η x hE]
    exact ite_eq_left hx
  rw [Measure.bind_apply hE k.aemeasurable,lintegral_congr_ae hId,
    ← Measure.bind_apply hIm η.aemeasurable,
    arrowRealKernel_represents B Q D hMass β hβ e he.measurable ν hν,
    Measure.map_apply he.measurable hIm,Set.preimage_image_eq _ he.injective]
end Markovization
section KernelOrder
variable {I X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Same information-order orientation as ExperimentLE. -/
def MarkovExperimentLE (P : I→Measure X) (Q : I→Measure Y) : Prop :=
  ∃ k : Kernel Y X, IsMarkovKernel k ∧ ∀ i,k ∘ₘ Q i=P i

theorem markovExperimentLE_refl (P : I→Measure X) : MarkovExperimentLE P P :=
  ⟨Kernel.id,inferInstance,fun _=>Measure.id_comp⟩

theorem markovExperimentLE_trans {P : I→Measure X} {Q : I→Measure Y} {T : I→Measure Z}
    (hPQ : MarkovExperimentLE P Q) (hQT : MarkovExperimentLE Q T) :
    MarkovExperimentLE P T := by
  obtain ⟨k,hk,hk'⟩ := hPQ
  obtain ⟨l,hl,hl'⟩ := hQT
  exact ⟨k ∘ₖ l,inferInstance,fun i => by rw [← Measure.comp_assoc,hl',hk']⟩

theorem kernelBind_ac (k : Kernel X Y) {μ ν : Measure X} (h : μ ≪ ν) :
    (k ∘ₘ μ) ≪ (k ∘ₘ ν) := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS h0
  have hm := Kernel.measurable_coe k hS
  simp only [Measure.bind_apply hS k.aemeasurable,lintegral_eq_zero_iff hm] at h0 ⊢
  exact h h0

theorem kernelBind_generated {P : I→Measure X} {Q : I→Measure Y} (k : Kernel X Y)
    (hk : ∀ i,k ∘ₘ P i=Q i) (ν : Measure X) (hν : CountablyGeneratedAC P ν) :
    CountablyGeneratedAC Q (k ∘ₘ ν) := by
  obtain ⟨J,hJ,hν⟩ := hν
  refine ⟨J,hJ,?_⟩
  have he : k ∘ₘ Measure.sum (fun j : J => P j)=Measure.sum (fun j : J => Q j) := by
    ext1 S hS
    rw [Measure.bind_apply hS k.aemeasurable,lintegral_sum_measure,Measure.sum_apply _ hS]
    exact tsum_congr fun j => (Measure.bind_apply hS k.aemeasurable).symm.trans
      (congrArg (fun a : Measure Y=>a S) (hk j))
  rw [← he]
  exact kernelBind_ac k hν

def kernelBandArrow {P : I→Measure X} {Q : I→Measure Y} (k : Kernel X Y)
    [IsMarkovKernel k] (hk : ∀ i,k ∘ₘ P i=Q i) : PositiveBandArrow P Q where
  map ν _ := k ∘ₘ ν
  finite ν _ _ := inferInstanceAs (IsFiniteMeasure (k ∘ₘ ν))
  mem ν _ hν := kernelBind_generated k hk ν hν
  add u v _ _ := by
    ext1 E hE
    simp only [Measure.bind_apply hE k.aemeasurable,Measure.add_apply,lintegral_add_measure]
  smul c u _ := Measure.bind_smul c u k.aemeasurable

theorem markovExperimentLE_implies_band {P : I→Measure X} {Q : I→Measure Y}
    [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (Q i)]
    (h : MarkovExperimentLE P Q) : ExperimentLE P Q := by
  obtain ⟨k,hk,hk'⟩ := h
  let D := kernelBandArrow k hk'
  refine ⟨D.toSignedLinear, ⟨D.toSignedLinear_positive,
    D.toSignedLinear_mass (fun _ _ _ => Measure.comp_apply_univ), ?_⟩⟩
  intro i
  letI : IsFiniteMeasure (D.map (Q i)) := D.finite _ (CountablyGeneratedAC.generator Q i)
  change D.signedVal _ = _
  rw [D.signedVal_positive (Q i) (CountablyGeneratedAC.generator Q i)]
  exact finite_signed_conversion_congr (hk' i)

theorem band_implies_markovExperimentLE {P : I→Measure X} {Q : I→Measure Y}
    [StandardBorelSpace X] [Nonempty X]
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    (β : Measure Y) [IsProbabilityMeasure β] (hβ : CountablyGeneratedAC Q β)
    (hdom : ∀ i,Q i≪β) (h : ExperimentLE P Q) :
    MarkovExperimentLE P Q := by
  obtain ⟨L,hL⟩ := h
  let D := signedBandArrow L hL.positive
  obtain ⟨k,hk,he⟩ := positiveBandArrow_has_markov_kernel Q P D
    (signedMassLeftInverse_arrow_mass L hL) β hβ
  exact ⟨k,hk,fun i=>(he _ (hdom i)).trans (signedMassLeftInverse_arrow_row L hL i)⟩

end KernelOrder

section SepDistance
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (a b c : Measure X) [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c]

theorem expTV_nonneg : 0 ≤ experimentTV a b := by
  rw [experimentTV_eq_overlapDistance,overlapDistance_eq_sub_mass]
  exact ENNReal.toReal_nonneg

theorem expTV_symm : experimentTV a b=experimentTV b a := by
  simp only [experimentTV_eq_overlapDistance,overlapDistance,measure_univ,inf_comm]

theorem expTV_triangle : experimentTV a c ≤ experimentTV a b + experimentTV b c := by
  have hab : a ≤ (a-b)+b := Measure.sub_le_iff_le_add.mp le_rfl
  have hbc : b ≤ (b-c)+c := Measure.sub_le_iff_le_add.mp le_rfl
  have h : a-c ≤ (a-b)+(b-c) := by
    apply Measure.sub_le_iff_le_add.mpr
    rw [add_assoc]
    exact hab.trans (add_le_add_right hbc _)
  simp only [experimentTV_eq_overlapDistance,overlapDistance_eq_sub_mass]
  have h' := ENNReal.toReal_mono (measure_ne_top ((a-b)+(b-c)) univ) (h univ)
  rw [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
  exact h'

theorem expTV_event_upper (E : Set X) (_hE : MeasurableSet E) :
    (a E).toReal ≤ (b E).toReal+experimentTV a b := by
  have hab : a ≤ (a-b)+b := Measure.sub_le_iff_le_add.mp le_rfl
  have hm := ENNReal.toReal_mono (measure_ne_top ((a-b)+b) E) (hab E)
  rw [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hm
  have h := ENNReal.toReal_mono (measure_ne_top (a-b) univ)
    (measure_mono (μ := a-b) (subset_univ E))
  rw [experimentTV_eq_overlapDistance,overlapDistance_eq_sub_mass]
  linarith

theorem expTV_map_le {f : X→Y} (hf : Measurable f) :
    experimentTV (a.map f) (b.map f) ≤ experimentTV a b := by
  have h : (a⊓b).map f ≤ a.map f⊓b.map f :=
    le_inf (Measure.map_mono inf_le_left hf) (Measure.map_mono inf_le_right hf)
  letI : IsFiniteMeasure (a.map f⊓b.map f) := isFiniteMeasure_of_le _ inf_le_left
  have hh := ENNReal.toReal_mono (measure_ne_top (a.map f⊓b.map f) univ) (h univ)
  rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ] at hh
  simp only [experimentTV_eq_overlapDistance,overlapDistance,measure_univ,ENNReal.toReal_one]
  linarith

end SepDistance
section CountableDenseLaws
variable {I X : Type*} [MeasurableSpace X]

/-- A countable sequence of labels is dense for this pseudometric. This
also covers repetitions and distance-zero classes. -/
def DenseExperimentLabels (d : I→I→ℝ) (j : ℕ→I) : Prop :=
  ∀ i ε, 0<ε → ∃ n,d i (j n)<ε

def experimentDenseMixture (P : I→Measure X) (j : ℕ→I) : Measure X :=
  Measure.sum fun n : ℕ => (((2:ℝ≥0∞)⁻¹)^n * (2:ℝ≥0∞)⁻¹) • P (j n)

variable (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)] (j : ℕ→I)
local notation "β₀" => experimentDenseMixture P j

instance experimentDenseMixture_probability : IsProbabilityMeasure β₀ := by
  constructor
  rw [experimentDenseMixture,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]
  rw [mul_comm,ENNReal.inv_mul_cancel (by norm_num) (by simp)]

theorem experimentDenseMixture_ac_row (n : ℕ) : P (j n) ≪ β₀ := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  rw [experimentDenseMixture,Measure.sum_apply _ hE,ENNReal.tsum_eq_zero] at hz
  have hn := hz n
  simp only [Measure.smul_apply,smul_eq_mul,mul_eq_zero] at hn
  rcases hn with (h|h)|h
  · exact (pow_ne_zero n (by norm_num : ((2:ℝ≥0∞)⁻¹)≠0) h).elim
  · norm_num at h
  · exact h

theorem experimentDenseMixture_generated : CountablyGeneratedAC P β₀ := by
  refine ⟨range j,countable_range j,Measure.AbsolutelyContinuous.mk fun E hE hz => ?_⟩
  rw [Measure.sum_apply _ hE,ENNReal.tsum_eq_zero] at hz
  rw [experimentDenseMixture,Measure.sum_apply _ hE,ENNReal.tsum_eq_zero]
  exact fun n=> by
    have h := hz ⟨j n,mem_range_self n⟩
    simp [Measure.smul_apply,smul_eq_mul,h]

theorem experimentDenseMixture_dominates {d : I→I→ℝ} (hp : RealizesExperimentMetric P d)
    (hj : DenseExperimentLabels d j) (i : I) : P i ≪ β₀ := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  refine ((ENNReal.toReal_eq_zero_iff _).mp ?_).resolve_right (measure_ne_top _ _)
  apply le_antisymm _ ENNReal.toReal_nonneg
  apply le_of_not_gt
  intro hpos
  obtain ⟨n,hn⟩ := hj i _ hpos
  have hupper := expTV_event_upper (P i) (P (j n)) E hE
  rw [experimentDenseMixture_ac_row P j n hz,ENNReal.toReal_zero,zero_add,hp] at hupper
  exact (not_lt_of_ge hupper) hn

theorem band_eq_markov_of_dense {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] {d : I→I→ℝ}
    (hp : RealizesExperimentMetric P d) (hj : DenseExperimentLabels d j) :
    ExperimentLE Q P ↔ MarkovExperimentLE Q P := by
  haveI : Nonempty Y := by
    by_contra h
    haveI : IsEmpty Y := not_nonempty_iff.mp h
    have hh : Q (j 0) univ=1 := measure_univ
    rw [show (univ : Set Y)=∅ from Subsingleton.elim _ _,measure_empty] at hh
    exact zero_ne_one hh
  exact ⟨band_implies_markovExperimentLE β₀ (experimentDenseMixture_generated P j)
    (experimentDenseMixture_dominates P j hp hj),markovExperimentLE_implies_band⟩

end CountableDenseLaws
section CountableThreshold
variable {I X : Type*} [Nonempty I] [DecidableEq I] [MeasurableSpace X]
attribute [local instance] cmpProfileCubeBorel
local instance {J : Type*} : BorelSpace (ThresholdCube J) := ⟨rfl⟩

theorem countableCube_standardBorel : StandardBorelSpace (ThresholdCube ℕ) := inferInstance

def countableThresholdProjection (j : ℕ→I) (u : ThresholdCube I) : ThresholdCube ℕ :=
  fun n=>u (j n)

theorem countableThresholdProjection_measurable (j : ℕ→I) :
    Measurable (countableThresholdProjection j) :=
  (continuous_pi (fun n=>continuous_apply (j n))).measurable

variable (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)] (j : ℕ→I)
local instance (i : I) : IsProbabilityMeasure (thresholdExperiment P i) :=
  thresholdExperiment_probability P i

def countableThresholdExperiment (i : I) : Measure (ThresholdCube ℕ) :=
  (thresholdExperiment P i).map (countableThresholdProjection j)

instance (i : I) : IsProbabilityMeasure (countableThresholdExperiment P j i) := by
  constructor
  rw [countableThresholdExperiment,Measure.map_apply (countableThresholdProjection_measurable j)
    MeasurableSet.univ,preimage_univ,measure_univ]

local notation "U₀" => countableThresholdExperiment P j

theorem countableThresholdExperiment_contraction (i k : I) :
    experimentTV (U₀ i) (U₀ k) ≤ experimentTV (P i) (P k) := by
  have h := expTV_map_le (thresholdExperiment P i) (thresholdExperiment P k)
    (countableThresholdProjection_measurable j)
  simp only [experimentTV_eq_overlapDistance] at h ⊢
  rw [← thresholdExperiment_pair_distance P i k] at h
  exact h

theorem countableThresholdExperiment_read_atom (i : I) (n : ℕ) :
    U₀ i (coordUp n) = (P i⊓P (j n)) univ := by
  classical
  have hN := (coordUp_clopen n).1.measurableSet
  rw [countableThresholdExperiment,Measure.map_apply (countableThresholdProjection_measurable j) hN]
  change thresholdExperiment P i (coordUp (j n)) = _
  have he : cubeUpAll ({j n}:Finset I)=coordUp (j n) := by simp [cubeUpAll]
  rw [← he]
  exact (thresholdSublaw_upAny P i {j n} MeasurableSet.univ).trans
    (congrArg (fun a : Measure X => a univ) (stateMeet_pair P i (j n)))

theorem countableThresholdExperiment_dense_isometric (n m : ℕ) :
    experimentTV (U₀ (j n)) (U₀ (j m))=experimentTV (P (j n)) (P (j m)) := by
  apply le_antisymm (countableThresholdExperiment_contraction P j _ _)
  have h := expTV_event_upper (U₀ (j m)) (U₀ (j n)) (coordUp m)
    ((coordUp_clopen m).1.measurableSet)
  rw [countableThresholdExperiment_read_atom,countableThresholdExperiment_read_atom,
    inf_idem,measure_univ,ENNReal.toReal_one,expTV_symm (U₀ (j m))] at h
  rw [experimentTV_eq_overlapDistance,overlapDistance,measure_univ,ENNReal.toReal_one]
  linarith

theorem countableThresholdExperiment_realizes {d : I→I→ℝ} (hP : RealizesExperimentMetric P d)
    (hj : DenseExperimentLabels d j) : RealizesExperimentMetric U₀ d := by
  intro a b
  apply le_antisymm
  · exact (countableThresholdExperiment_contraction P j a b).trans_eq (hP a b)
  · apply le_of_not_gt
    intro h
    let ε := (d a b - experimentTV (U₀ a) (U₀ b))/5
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨n,hn⟩ := hj a ε hε
    obtain ⟨m,hm⟩ := hj b ε hε
    have hn' : experimentTV (P a) (P (j n)) < ε := (hP a _).trans_lt hn
    have hm' : experimentTV (P (j m)) (P b) < ε := by
      rw [expTV_symm (P (j m)),hP]
      exact hm
    have hc₁ := (countableThresholdExperiment_contraction P j a (j n)).trans hn'.le
    have hc₂ := (countableThresholdExperiment_contraction P j (j m) b).trans hm'.le
    have ht₁ := expTV_triangle (P a) (P (j n)) (P b)
    have ht₂ := expTV_triangle (P (j n)) (P (j m)) (P b)
    have ht₃ := expTV_triangle (U₀ (j n)) (U₀ a) (U₀ (j m))
    have ht₄ := expTV_triangle (U₀ a) (U₀ b) (U₀ (j m))
    rw [hP] at ht₁
    rw [countableThresholdExperiment_dense_isometric P j,
      expTV_symm (U₀ (j n)) (U₀ a)] at ht₃
    rw [expTV_symm (U₀ b) (U₀ (j m))] at ht₄
    dsimp [ε] at hn' hm' hc₁ hc₂
    linarith

theorem countableThresholdExperiment_exact_profile {d : I→I→ℝ} (hP : RealizesExperimentMetric P d)
    (hj : DenseExperimentLabels d j) :
    experimentSubsetProfile U₀=experimentSubsetProfile P := by
  have ht : RealizesExperimentMetric (thresholdExperiment P) d := by
    intro i k
    rw [experimentTV_eq_overlapDistance,← thresholdExperiment_pair_distance P i k,
      ← experimentTV_eq_overlapDistance,hP]
  have hbe : ExperimentLE U₀ (thresholdExperiment P) := by
    apply markovExperimentLE_implies_band
    let hf := countableThresholdProjection_measurable j
    exact ⟨Kernel.deterministic _ hf,inferInstance,
      fun i=>Measure.deterministic_comp_eq_map hf⟩
  exact (subsetProfile_preserved_by_fixed_metric_comparison U₀ (thresholdExperiment P)
    (countableThresholdExperiment_realizes P j hP hj) ht hbe).trans
    ((finiteMeetMasses_iff_subsetProfile (thresholdExperiment P) P).mp
      (thresholdExperiment_meet_mass P))
end CountableThreshold
section CountableThresholdRep
variable {I X : Type*} [Nonempty I] [DecidableEq I] [MeasurableSpace X]
attribute [local instance] cmpProfileCubeBorel
local instance {J : Type*} : BorelSpace (ThresholdCube J) := ⟨rfl⟩
local instance : StandardBorelSpace (ThresholdCube ℕ) := countableCube_standardBorel
variable (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)] (j : ℕ→I)

theorem stateMeet_relabel (F : Finset ℕ) (hF : F.Nonempty) :
    stateMeet (fun n => P (j n)) F hF =
      stateMeet P (F.image j) (hF.image j) := by
  apply le_antisymm
  · apply stateMeet_greatest
    intro i hi
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
    exact stateMeet_le _ _ _ hn
  · apply stateMeet_greatest
    intro n hn
    exact stateMeet_le _ _ _ (Finset.mem_image_of_mem _ hn)

theorem countableThresholdProjection_preimage (F : Finset ℕ) :
    (countableThresholdProjection j) ⁻¹' cubeUpAll F = cubeUpAll (F.image j) := by
  ext x
  simp only [mem_preimage,cubeUpAll,mem_iInter]
  refine ⟨fun h i hi => ?_,fun h n hn=> h (j n) (Finset.mem_image_of_mem _ hn)⟩
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
  exact h n hn

theorem countableThresholdExperiment_restricted (n : ℕ) :
    countableThresholdExperiment P j (j n)=thresholdExperiment (fun m=>P (j m)) n := by
  let U := countableThresholdExperiment P j (j n)
  letI : U.Regular := by
    unfold U countableThresholdExperiment
    infer_instance
  apply thresholdExperiment_canonical
  · apply Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self
    rw [Measure.restrict_apply_univ,countableThresholdExperiment_read_atom,
      inf_idem,measure_univ,measure_univ]
  · intro F hn
    rw [countableThresholdExperiment,Measure.map_apply (countableThresholdProjection_measurable j)
      (cubeUpAll_clopen F).1.measurableSet,
      countableThresholdProjection_preimage]
    exact (thresholdSublaw_upAll P _ (Finset.mem_image_of_mem j hn) MeasurableSet.univ).trans
      (congrArg (fun a : Measure X => a univ) (stateMeet_relabel P j F ⟨n,hn⟩).symm)

theorem experimentTV_eq_zero_forces_equal {a b : Measure X}
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] (h : experimentTV a b=0) : a=b := by
  ext1 S hS
  have h₁ := expTV_event_upper a b S hS
  have h₂ := expTV_event_upper b a S hS
  rw [h,add_zero] at h₁
  rw [expTV_symm b a,h,add_zero] at h₂
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (le_antisymm h₁ h₂)

variable [StandardBorelSpace X]

theorem countableThresholdExperiment_markov_greatest_own {d : I→I→ℝ}
    (hP : RealizesExperimentMetric P d) (hj : DenseExperimentLabels d j) :
    MarkovExperimentLE P (countableThresholdExperiment P j) := by
  haveI : Nonempty X := by
    by_contra h
    haveI : IsEmpty X := not_nonempty_iff.mp h
    have hh : P (j 0) univ=1 := measure_univ
    rw [show (univ : Set X)=∅ from Subsingleton.elim _ _,measure_empty] at hh
    exact zero_ne_one hh
  let U := countableThresholdExperiment P j
  let P₁ (n : ℕ) := P (j n)
  let U₁ (n : ℕ) := U (j n)
  letI (n : ℕ) : IsProbabilityMeasure (P₁ n) := inferInstanceAs (IsProbabilityMeasure (P (j n)))
  letI (n : ℕ) : IsProbabilityMeasure (U₁ n) := inferInstanceAs (IsProbabilityMeasure (U (j n)))
  have he : U₁=thresholdExperiment P₁ := funext (countableThresholdExperiment_restricted P j)
  have hle : ExperimentLE P₁ U₁ := by
    conv_rhs => rw [he]
    exact experimentLE_threshold P₁
  let β := experimentDenseMixture U₁ id
  obtain ⟨k,hk,hk'⟩ := band_implies_markovExperimentLE β
    (experimentDenseMixture_generated U₁ id) (fun n=>experimentDenseMixture_ac_row U₁ id n) hle
  refine ⟨k,hk,fun i=>experimentTV_eq_zero_forces_equal ?_⟩
  let V (i : I) := k ∘ₘ U i
  have hv : ExperimentLE V U := markovExperimentLE_implies_band ⟨k,hk,fun _=>rfl⟩
  have hV (a b : I) : experimentTV (V a) (V b) ≤ experimentTV (U a) (U b) := by
    simpa only [experimentTV_eq_overlapDistance] using experimentLE_pair_distance hv a b
  change experimentTV (V i) (P i)=0
  refine le_antisymm (le_of_not_gt ?_) (expTV_nonneg (V i) (P i))
  intro hpos
  obtain ⟨n,hn⟩ := hj i _ (half_pos hpos)
  have hC := (countableThresholdExperiment_realizes P j hP hj) i (j n)
  have htri := expTV_triangle (V i) (V (j n)) (P i)
  have hRow : V (j n)=P (j n) := hk' n
  have hBound := hV i (j n)
  rw [hC] at hBound
  have hc' : experimentTV (V (j n)) (P i)=d i (j n) := by
    simp only [experimentTV_eq_overlapDistance,hRow]
    rw [← experimentTV_eq_overlapDistance,expTV_symm,hP]
  rw [hc'] at htri
  linarith

end CountableThresholdRep
section CountableExactProfiles
universe u v
variable {I : Type u} [Nonempty I] [DecidableEq I]
attribute [local instance] cmpProfileCubeBorel
local instance {J : Type*} : BorelSpace (ThresholdCube J) := ⟨rfl⟩
local instance : StandardBorelSpace (ThresholdCube ℕ) := countableCube_standardBorel
variable {d : I→I→ℝ} (hDom : ∀ i j,d i j≤1)
variable (j : ℕ→I) (hj : DenseExperimentLabels d j)

def countableCanonicalProfile (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) :
    I→Measure (ThresholdCube ℕ) :=
  countableThresholdExperiment (subsetProfileExperiment w hw.1) j

instance (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) (i : I) :
    IsProbabilityMeasure (countableCanonicalProfile j w hw i) := by
  unfold countableCanonicalProfile
  infer_instance

include hDom hj

theorem countableCanonicalProfile_realizes (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) :
    RealizesExperimentMetric (countableCanonicalProfile j w hw) d :=
  countableThresholdExperiment_realizes _ j (subsetProfileExperiment_realizes hDom w hw) hj

theorem countableCanonicalProfile_exact (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) :
    experimentSubsetProfile (countableCanonicalProfile j w hw)=w :=
  (countableThresholdExperiment_exact_profile _ j (subsetProfileExperiment_realizes hDom w hw) hj).trans
    (subsetProfileExperiment_exact w hw.1)

theorem countableCanonicalProfile_greatest (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w)
    {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] (hQ : experimentSubsetProfile Q=w) :
    MarkovExperimentLE Q (countableCanonicalProfile j w hw) := by
  let P := subsetProfileExperiment w hw.1
  have hEq : experimentSubsetProfile P=experimentSubsetProfile Q :=
    (subsetProfileExperiment_exact w hw.1).trans hQ.symm
  have hU := thresholdExperiment_same_of_profile P Q ((finiteMeetMasses_iff_subsetProfile P Q).mpr hEq)
  have hι : countableCanonicalProfile j w hw=countableThresholdExperiment Q j :=
    funext (fun i=>congrArg (fun a : Measure (ThresholdCube I) => a.map (countableThresholdProjection j))
      (congrFun hU i))
  have hd : RealizesExperimentMetric Q d := by
    intro a b
    have hmeets := (finiteMeetMasses_iff_subsetProfile P Q).mpr hEq
      ({a,b}:Finset I) ⟨a,Finset.mem_insert_self a _⟩
    rw [stateMeet_pair,stateMeet_pair] at hmeets
    calc
      experimentTV (Q a) (Q b)=experimentTV (P a) (P b) := by
        simp only [experimentTV_eq_overlapDistance,overlapDistance,measure_univ,← hmeets]
      _ = d a b := subsetProfileExperiment_realizes hDom w hw a b
  rw [hι]
  exact countableThresholdExperiment_markov_greatest_own Q j hd hj

theorem countableCanonicalProfile_unique_greatest (w : SubsetProfileWeights I)
    (hw : SubsetProfileFor d w)
    {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
    (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)] (hQ : experimentSubsetProfile Q=w)
    (hGreat : MarkovExperimentLE (countableCanonicalProfile j w hw) Q) :
    MarkovExperimentLE Q (countableCanonicalProfile j w hw) ∧
      MarkovExperimentLE (countableCanonicalProfile j w hw) Q :=
  ⟨countableCanonicalProfile_greatest hDom j hj w hw Q hQ,hGreat⟩

omit hDom hj in
theorem markov_common_bounds_same_profile
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : I→Measure X) (Q : I→Measure Y) (R : I→Measure Z)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)] [∀ i,IsProbabilityMeasure (R i)]
    (hp : RealizesExperimentMetric P d) (hq : RealizesExperimentMetric Q d)
    (hr : RealizesExperimentMetric R d)
    (h : (MarkovExperimentLE P R ∧ MarkovExperimentLE Q R) ∨
      (MarkovExperimentLE R P ∧ MarkovExperimentLE R Q)) :
    experimentSubsetProfile P=experimentSubsetProfile Q :=
  comparable_common_bounds_preserve_profile P Q R hp hq hr (h.imp
    (fun z=>⟨markovExperimentLE_implies_band z.1,markovExperimentLE_implies_band z.2⟩)
    (fun z=>⟨markovExperimentLE_implies_band z.1,markovExperimentLE_implies_band z.2⟩))

end CountableExactProfiles

section MeasurableRelabel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem expTV_map_equiv (e : X ≃ᵐ Y) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    experimentTV (P.map e) (Q.map e)=experimentTV P Q := by
  apply le_antisymm (expTV_map_le P Q e.measurable)
  have h := expTV_map_le (P.map e) (Q.map e) e.symm.measurable
  simp only [experimentTV_eq_overlapDistance,Measure.map_map e.symm.measurable e.measurable,
    e.symm_comp_self,Measure.map_id] at h ⊢
  exact h

theorem markovExperimentLE_map_measurableEquiv {I : Type*} (P : I→Measure X) (e : X ≃ᵐ Y) :
    MarkovExperimentLE P (fun i=>(P i).map e) := by
  refine ⟨Kernel.deterministic e.symm e.symm.measurable,inferInstance,fun i=>?_⟩
  rw [Measure.deterministic_comp_eq_map e.symm.measurable,
    Measure.map_map e.symm.measurable e.measurable,e.symm_comp_self,Measure.map_id]
end MeasurableRelabel

section StandardBorelProfileClasses
universe u
variable {I : Type u} [Nonempty I] [DecidableEq I]
attribute [local instance] cmpProfileCubeBorel
local instance {J : Type*} : BorelSpace (ThresholdCube J) := ⟨rfl⟩
local instance : StandardBorelSpace (ThresholdCube ℕ) := countableCube_standardBorel

/-- Same original measurable-space structure and all original state laws,
with standard Borelness added and the order interpreted by actual kernels. -/
structure StandardBorelExperimentAtMetric (d : I→I→ℝ) extends ExperimentAtMetric d where
  standard : @StandardBorelSpace Outcome measurable

def StandardBorelExperimentAtMetric.profile {d : I→I→ℝ}
    (a : StandardBorelExperimentAtMetric d) : SubsetProfileWeights I :=
  a.toExperimentAtMetric.profile

def StandardBorelExperimentAtMetric.below {d : I→I→ℝ}
    (a b : StandardBorelExperimentAtMetric d) : Prop :=
  letI := a.measurable
  letI := b.measurable
  MarkovExperimentLE a.law b.law

theorem StandardBorelExperimentAtMetric.profile_valid {d : I→I→ℝ}
    (a : StandardBorelExperimentAtMetric d) : SubsetProfileFor d a.profile :=
  a.toExperimentAtMetric.profile_valid

theorem StandardBorelExperimentAtMetric.below_preserves {d : I→I→ℝ}
    (a b : StandardBorelExperimentAtMetric d) (h : a.below b) :
    a.profile=b.profile := by
  letI := a.measurable
  letI := b.measurable
  letI := a.probability
  letI := b.probability
  exact subsetProfile_preserved_by_fixed_metric_comparison a.law b.law a.distance b.distance
    (markovExperimentLE_implies_band h)

abbrev CountableCubeAt := ULift.{u} (ThresholdCube ℕ)

local instance : StandardBorelSpace (CountableCubeAt.{u}) := by
  let b := upgradeStandardBorel (ThresholdCube ℕ)
  let τ := b.toTopologicalSpace
  letI : TopologicalSpace (ThresholdCube ℕ) := τ
  letI : @PolishSpace (ThresholdCube ℕ) τ := b.toPolishSpace
  letI : @BorelSpace (ThresholdCube ℕ) τ _ := b.toBorelSpace
  let e : CountableCubeAt.{u} ≃ ThresholdCube ℕ := Equiv.ulift
  let τ' : TopologicalSpace (CountableCubeAt.{u}) := TopologicalSpace.induced e τ
  letI : TopologicalSpace (CountableCubeAt.{u}) := τ'
  haveI : @PolishSpace (CountableCubeAt.{u}) τ' := @Equiv.polishSpace_induced _ _ τ b.toPolishSpace e
  haveI : @BorelSpace (CountableCubeAt.{u}) τ' _ :=
    (MeasurableEquiv.ulift : CountableCubeAt.{u} ≃ᵐ ThresholdCube ℕ).measurableEmbedding.borelSpace
      (by constructor; rfl)
  exact @standardBorel_of_polish _ _ τ' _ _

private def cubeUplift : ThresholdCube ℕ ≃ᵐ CountableCubeAt.{u} :=
  MeasurableEquiv.ulift.symm

variable {d : I→I→ℝ} (hDom : ∀ i j,d i j≤1)
variable (j : ℕ→I) (hj : DenseExperimentLabels d j)

def standardCanonicalMetricRealization (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) :
    StandardBorelExperimentAtMetric d where
  Outcome := CountableCubeAt.{u}
  measurable := inferInstance
  standard := inferInstance
  law i := (countableCanonicalProfile j w hw i).map cubeUplift
  probability i := inferInstanceAs (IsProbabilityMeasure ((countableCanonicalProfile j w hw i).map cubeUplift))
  distance := fun i k => (expTV_map_equiv cubeUplift _ _).trans
    (countableCanonicalProfile_realizes hDom j hj w hw i k)

include hDom j hj

theorem standardCanonicalMetricRealization_profile (w : SubsetProfileWeights I)
    (hw : SubsetProfileFor d w) :
    (standardCanonicalMetricRealization hDom j hj w hw).profile=w := by
  let a := standardCanonicalMetricRealization hDom j hj w hw
  let U := countableCanonicalProfile j w hw
  change experimentSubsetProfile (fun i => (U i).map cubeUplift)=w
  have hm : ExperimentLE U (fun i=>(U i).map cubeUplift) :=
    markovExperimentLE_implies_band (markovExperimentLE_map_measurableEquiv U cubeUplift)
  exact (subsetProfile_preserved_by_fixed_metric_comparison U (fun i=>(U i).map cubeUplift)
    (countableCanonicalProfile_realizes hDom j hj w hw) a.distance hm).symm.trans
    (countableCanonicalProfile_exact hDom j hj w hw)

theorem standardCanonicalMetricRealization_greatest (w : SubsetProfileWeights I)
    (hw : SubsetProfileFor d w) (a : StandardBorelExperimentAtMetric d) (h : a.profile=w) :
    a.below (standardCanonicalMetricRealization hDom j hj w hw) := by
  letI := a.measurable
  letI := a.probability
  letI := a.standard
  change MarkovExperimentLE a.law
    (fun i=>(countableCanonicalProfile j w hw i).map cubeUplift)
  exact markovExperimentLE_trans (countableCanonicalProfile_greatest hDom j hj w hw a.law h)
    (markovExperimentLE_map_measurableEquiv (countableCanonicalProfile j w hw) cubeUplift)

omit hDom j hj in
def markovMetricComparabilitySetoid (d : I→I→ℝ) : Setoid (StandardBorelExperimentAtMetric d) where
  r := Relation.EqvGen StandardBorelExperimentAtMetric.below
  iseqv := ⟨Relation.EqvGen.refl,fun h=>Relation.EqvGen.symm _ _ h,
    fun h k=>Relation.EqvGen.trans _ _ _ h k⟩

theorem markovMetricComparability_iff_profile (a b : StandardBorelExperimentAtMetric d) :
    (markovMetricComparabilitySetoid d).r a b ↔ a.profile=b.profile := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact x.below_preserves y h
    | refl x => rfl
    | symm x y h ih => exact ih.symm
    | trans x y z h k ih ih' => exact ih.trans ih'
  · intro h
    let c := standardCanonicalMetricRealization hDom j hj a.profile a.profile_valid
    exact Relation.EqvGen.trans a c b
      (Relation.EqvGen.rel a c (standardCanonicalMetricRealization_greatest hDom j hj _ _ a rfl))
      (Relation.EqvGen.symm b c (Relation.EqvGen.rel b c
        (standardCanonicalMetricRealization_greatest hDom j hj _ _ b h.symm)))

def markovMetricComponentProfileMap :
    Quotient (markovMetricComparabilitySetoid d)→{w : SubsetProfileWeights I // SubsetProfileFor d w} :=
  Quotient.lift (fun a : StandardBorelExperimentAtMetric d => ⟨a.profile,a.profile_valid⟩)
    (fun a b h => Subtype.ext ((markovMetricComparability_iff_profile hDom j hj a b).mp h))

theorem markovMetricComponentProfileMap_bijective :
    Bijective (markovMetricComponentProfileMap hDom j hj) := by
  constructor
  · intro a b
    induction a,b using Quotient.inductionOn₂ with
    | _ a b =>
      intro h
      apply Quotient.sound
      exact (markovMetricComparability_iff_profile hDom j hj a b).mpr
        (congrArg (fun w : {w : SubsetProfileWeights I // SubsetProfileFor d w} => w.val) h)
  · intro w
    exact ⟨Quotient.mk _ (standardCanonicalMetricRealization hDom j hj w.val w.property),
      Subtype.ext (standardCanonicalMetricRealization_profile hDom j hj w.val w.property)⟩

def markovMetricComponents_equiv_profiles :
    Quotient (markovMetricComparabilitySetoid d)≃{w : SubsetProfileWeights I // SubsetProfileFor d w} :=
  Equiv.ofBijective _ (markovMetricComponentProfileMap_bijective hDom j hj)

theorem greatest_standardBorel_metric_iff_unique :
    (∃ a : StandardBorelExperimentAtMetric d,∀ b : StandardBorelExperimentAtMetric d,b.below a) ↔
      ∃! w : SubsetProfileWeights I, SubsetProfileFor d w := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a.profile,a.profile_valid,?_⟩
    intro w hw
    rw [← standardCanonicalMetricRealization_profile hDom j hj w hw]
    exact StandardBorelExperimentAtMetric.below_preserves _ _ (h _)
  · rintro ⟨w,hw,hu⟩
    exact ⟨standardCanonicalMetricRealization hDom j hj w hw, fun b =>
      standardCanonicalMetricRealization_greatest hDom j hj w hw b (hu b.profile b.profile_valid)⟩

theorem standardBorel_metric_realizable_iff_finite (hDiag : ∀ i,d i i=0) :
    Nonempty (StandardBorelExperimentAtMetric d) ↔
      ∀ (F : Finset I),F.Nonempty → ∃ w : LocalSubsetProfileWeights F,FeasibleLocalSubsetProfile d F w := by
  constructor
  · rintro ⟨a⟩
    exact (metric_realizable_iff_finite_subsets d hDiag hDom).mp ⟨a.toExperimentAtMetric⟩
  · intro h
    obtain ⟨a⟩ := (metric_realizable_iff_finite_subsets d hDiag hDom).mpr h
    exact ⟨standardCanonicalMetricRealization hDom j hj a.profile a.profile_valid⟩

end StandardBorelProfileClasses
section PrintedSeparableProfiles
universe u v
variable {I : Type u} [Nonempty I] [DecidableEq I]
attribute [local instance] cmpProfileCubeBorel
local instance {J : Type*} : BorelSpace (ThresholdCube J) := ⟨rfl⟩

/-- Dense in the pseudometric, equivalently dense after collapsing all
distance-zero labels. No measurable structure on labels is imposed. -/
def SeparableExperimentMetric (d : I→I→ℝ) : Prop :=
  ∃ J : Set I, J.Countable ∧ ∀ i ε, 0<ε → ∃ r ∈ J,d i r<ε

theorem separableExperimentMetric_iff_dense_sequence (d : I→I→ℝ) :
    SeparableExperimentMetric d ↔ ∃ j : ℕ→I,DenseExperimentLabels d j := by
  constructor
  · rintro ⟨J,hJ,h⟩
    obtain ⟨r,hr,_⟩ := h (Classical.choice ‹Nonempty I›) 1 zero_lt_one
    obtain ⟨j,hj⟩ := hJ.exists_eq_range ⟨r,hr⟩
    refine ⟨j,fun i ε hε=>?_⟩
    obtain ⟨k,hk,hkk⟩ := h i ε hε
    rw [hj] at hk
    obtain ⟨n,rfl⟩ := hk
    exact ⟨n,hkk⟩
  · rintro ⟨j,hj⟩
    refine ⟨range j,countable_range j,fun i ε hε=>?_⟩
    obtain ⟨n,hn⟩ := hj i ε hε
    exact ⟨j n,mem_range_self n,hn⟩

theorem standardBorelExperiment_below_iff_band {d : I→I→ℝ} (hS : SeparableExperimentMetric d)
    (a b : StandardBorelExperimentAtMetric d) :
    a.below b ↔ a.toExperimentAtMetric.below b.toExperimentAtMetric := by
  letI := a.measurable
  letI := b.measurable
  letI := a.probability
  letI := b.probability
  letI := a.standard
  obtain ⟨j,hj⟩ := (separableExperimentMetric_iff_dense_sequence d).mp hS
  exact (band_eq_markov_of_dense b.law j a.law b.distance hj).symm

theorem standardBorelMetric_common_bounds_same_profile {d : I→I→ℝ}
    (a b c : StandardBorelExperimentAtMetric d)
    (h : (a.below c ∧ b.below c) ∨ (c.below a ∧ c.below b)) :
    a.profile=b.profile := by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact (a.below_preserves c ha).trans (b.below_preserves c hb).symm
  · exact (c.below_preserves a ha).symm.trans (c.below_preserves b hb)

/-- The printed countable-cube realization is itself greatest under actual
state-independent kernels, for every standard Borel outcome type. -/
theorem printed_countable_cube_greatest_every_profile
    {d : I→I→ℝ} (hDom : ∀ i j,d i j≤1) (hS : SeparableExperimentMetric d)
    (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) :
    ∃ (U : I→Measure (ThresholdCube ℕ)) (hU : ∀ i,IsProbabilityMeasure (U i)),
      letI := hU
      RealizesExperimentMetric U d ∧ experimentSubsetProfile U=w ∧
      ∀ {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
        (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)],
          experimentSubsetProfile Q=w → MarkovExperimentLE Q U := by
  obtain ⟨j,hj⟩ := (separableExperimentMetric_iff_dense_sequence d).mp hS
  exact ⟨countableCanonicalProfile j w hw,inferInstance,
    countableCanonicalProfile_realizes hDom j hj w hw,
    countableCanonicalProfile_exact hDom j hj w hw,
    fun Q _ hQ=>countableCanonicalProfile_greatest hDom j hj w hw Q hQ⟩

/-- Exact scope of dcbb Theorem 12.2.2: the full metric classification
on standard Borel experiments with genuine Markov arrows, a physical
countable cube in each profile, and no bound across distinct profiles. -/
theorem printed_separable_metrics_give_genuine_kernels
    (d : I→I→ℝ) (hDom : ∀ i j,d i j≤1) (hDiag : ∀ i,d i i=0)
    (hS : SeparableExperimentMetric d) :
    ((Nonempty (StandardBorelExperimentAtMetric d)) ↔
      ∀ (F : Finset I),F.Nonempty→∃ w : LocalSubsetProfileWeights F,FeasibleLocalSubsetProfile d F w) ∧
    (∀ a b : StandardBorelExperimentAtMetric d,
      a.below b ↔ a.toExperimentAtMetric.below b.toExperimentAtMetric) ∧
    (∃ e : Quotient (markovMetricComparabilitySetoid d) ≃ {w : SubsetProfileWeights I // SubsetProfileFor d w},
      ∀ a : StandardBorelExperimentAtMetric d,(e (Quotient.mk _ a)).val=a.profile) ∧
    (∀ w (_hw : SubsetProfileFor d w),
      ∃ (U : I→Measure (ThresholdCube ℕ)) (hU : ∀ i,IsProbabilityMeasure (U i)),
        letI := hU
        RealizesExperimentMetric U d ∧ experimentSubsetProfile U=w ∧
        ∀ {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
          (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (Q i)],
            experimentSubsetProfile Q=w → MarkovExperimentLE Q U) ∧
    ((∃ a : StandardBorelExperimentAtMetric d,∀ b : StandardBorelExperimentAtMetric d,b.below a) ↔
      ∃! w : SubsetProfileWeights I, SubsetProfileFor d w) ∧
    (∀ a b c : StandardBorelExperimentAtMetric d,
      (a.below c ∧ b.below c) ∨ (c.below a ∧ c.below b) → a.profile=b.profile) := by
  obtain ⟨j,hj⟩ := (separableExperimentMetric_iff_dense_sequence d).mp hS
  exact ⟨standardBorel_metric_realizable_iff_finite hDom j hj hDiag,
    standardBorelExperiment_below_iff_band hS,
    ⟨markovMetricComponents_equiv_profiles hDom j hj,fun _=>rfl⟩,
    printed_countable_cube_greatest_every_profile hDom hS,
    greatest_standardBorel_metric_iff_unique hDom j hj,
    standardBorelMetric_common_bounds_same_profile⟩

#print axioms positiveBandArrow_has_markov_kernel
#print axioms markovExperimentLE_implies_band
#print axioms countableThresholdExperiment_restricted
#print axioms countableCanonicalProfile_greatest
#print axioms countableCanonicalProfile_unique_greatest
#print axioms markovMetricComponents_equiv_profiles
#print axioms standardBorelExperiment_below_iff_band
#print axioms printed_countable_cube_greatest_every_profile
#print axioms printed_separable_metrics_give_genuine_kernels

end PrintedSeparableProfiles
end
end InvariantsAndUniversality.MeasureGeometry
