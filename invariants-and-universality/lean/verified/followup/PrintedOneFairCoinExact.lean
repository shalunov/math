module
public import FairBinaryGlobalSectionUpper
public import MetricDecoding
public import Mathlib.Data.Fintype.Pigeonhole
public import PrintedInformationInterval
public import Mathlib.Data.Nat.Factorial.Basic
public import PrintedThresholdStability
public import FiniteSimplex
public import OptimalDomination
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import PrintedSharpFiniteRisks
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import all FairBinaryGlobalSectionUpper
import all PrintedThresholdStability
import all MetricDecoding
import all PrintedSharpFiniteRisks
public section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section







section PhysicalCarrier
set_option maxHeartbeats 600000
set_option linter.style.haveILetI false
variable {S J : Type*} [MeasurableSpace S] [Fintype J]

/-- Monotone tags define genuine subsections of every finite law, with
constant tags on its singular remainder against the one fixed carrier. -/
structure FairPhysicalTags (S J : Type*) [MeasurableSpace S] [Fintype J] where
  weight : J→S→ℝ≥0∞→ℝ≥0∞
  measured : ∀ j,Measurable (uncurry (weight j))
  sum_eq : ∀ x t,∑ j,weight j x t=t
  mono : ∀ j x,Monotone (weight j x)
  singular : J→ℝ≥0
  singular_sum : ∑ j,singular j=1

theorem FairPhysicalTags.weight_le (H : FairPhysicalTags S J) (j : J) (x : S) (t : ℝ≥0∞) :
    H.weight j x t≤t := by
  exact (Finset.single_le_sum (f:=fun j=>H.weight j x t) (fun _ _=>by positivity)
    (Finset.mem_univ j)).trans_eq (H.sum_eq x t)

theorem FairPhysicalTags.weight_zero (H : FairPhysicalTags S J) (j : J) (x : S) :
    H.weight j x 0=0 := nonpos_iff_eq_zero.mp (H.weight_le j x 0)

def fairCarrierDensity (H : FairPhysicalTags S J) (κ a : Measure S) (j : J) (x : S) : ℝ≥0∞ :=
  H.weight j x (a.rnDeriv κ x)

theorem fairCarrierDensity_measurable (H : FairPhysicalTags S J) (κ a : Measure S) (j : J) :
    Measurable (fairCarrierDensity H κ a j) :=
  (H.measured j).comp (measurable_id.prodMk (Measure.measurable_rnDeriv a κ))

def fairCarrierTag (H : FairPhysicalTags S J) (κ a : Measure S) (j : J) : Measure S :=
  κ.withDensity (fairCarrierDensity H κ a j)+H.singular j • a.singularPart κ

lemma fairCarrierTag_le (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] (j : J) : fairCarrierTag H κ a j≤a := by
  conv_rhs => rw [←Measure.rnDeriv_add_singularPart a κ]
  unfold fairCarrierTag
  apply add_le_add
  · exact withDensity_mono (ae_of_all _ fun x=>H.weight_le j x _)
  · have hj : H.singular j≤1 := by
      rw [←H.singular_sum]
      exact Finset.single_le_sum (f:=H.singular) (fun _ _=>by positivity) (Finset.mem_univ j)
    intro C
    simp only [Measure.smul_apply,NNReal.smul_def]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (zero_le : 0≤a.singularPart κ C)).trans_eq (one_mul _)

instance fairCarrierTag_finite (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] (j : J) : IsFiniteMeasure (fairCarrierTag H κ a j) :=
  isFiniteMeasure_of_le _ (fairCarrierTag_le H κ a j)

theorem fairCarrierTag_sum (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] :
    ∑ j,fairCarrierTag H κ a j=a := by
  have hAC : ∑ j,κ.withDensity (fairCarrierDensity H κ a j)=κ.withDensity (a.rnDeriv κ) := by
    rw [←Measure.sum_fintype,←withDensity_tsum (fun i=>fairCarrierDensity_measurable H κ a i)]
    congr 1
    funext x
    rw [tsum_fintype,Finset.sum_apply]
    exact H.sum_eq x _
  unfold fairCarrierTag
  rw [Finset.sum_add_distrib,hAC,←Finset.sum_smul,H.singular_sum,one_smul,Measure.rnDeriv_add_singularPart]

theorem fairCarrierTag_restrict (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] (j : J) {C : Set S} (hC : MeasurableSet C) :
    fairCarrierTag H κ (a.restrict C) j=(fairCarrierTag H κ a j).restrict C := by
  unfold fairCarrierTag
  rw [Measure.singularPart_restrict _ _ hC,Measure.restrict_add,Measure.restrict_smul,
    restrict_withDensity hC,←withDensity_indicator hC]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_restrict a κ hC] with x hx
  unfold fairCarrierDensity
  rw [hx]
  by_cases hx' : x∈C
  · simp [Set.indicator_of_mem hx']
  · simp [Set.indicator_of_notMem hx',H.weight_zero]

lemma fairCarrier_common_cut (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a]
    [IsFiniteMeasure b] :
    ∃ C : Set S, MeasurableSet C ∧ κ Cᶜ=0 ∧
      (a.singularPart κ) C=0 ∧ (b.singularPart κ) C=0 := by
  obtain ⟨C,hC,hA,hK⟩ := Measure.mutuallySingular_singularPart (a+b) κ
  rw [Measure.singularPart_add,Measure.add_apply,add_eq_zero] at hA
  exact ⟨C,hC,hK,hA.1,hA.2⟩

lemma fairCarrierTag_cut_ac (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] (j : J) {C : Set S} (hC : MeasurableSet C)
    (hκ : κ Cᶜ=0) (ha : a.singularPart κ C=0) :
    (fairCarrierTag H κ a j).restrict C=κ.withDensity (fairCarrierDensity H κ a j) := by
  have hA : (κ.withDensity (fairCarrierDensity H κ a j)).restrict C =
      κ.withDensity (fairCarrierDensity H κ a j) :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (withDensity_absolutelyContinuous _ _ hκ))
  have hB : (a.singularPart κ).restrict C=0 := Measure.restrict_eq_zero.mpr ha
  rw [fairCarrierTag,Measure.restrict_add,Measure.restrict_smul,hA,hB,smul_zero,add_zero]

lemma fairCarrierTag_cut_singular (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] (j : J) {C : Set S} (hC : MeasurableSet C)
    (hκ : κ Cᶜ=0) (ha : a.singularPart κ C=0) :
    (fairCarrierTag H κ a j).restrict Cᶜ=H.singular j • (a.restrict Cᶜ) := by
  have hA : (κ.withDensity (fairCarrierDensity H κ a j)).restrict Cᶜ=0 :=
    Measure.restrict_eq_zero.mpr (withDensity_absolutelyContinuous _ _ hκ)
  have hB : (a.singularPart κ).restrict Cᶜ=a.restrict Cᶜ := by
    have h := Measure.singularPart_eq_restrict (s:=Cᶜ) (by simpa using ha) hκ
    rw [←h]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using ha))
  rw [fairCarrierTag,Measure.restrict_add,Measure.restrict_smul,hA,hB,zero_add]

lemma fairCarrier_cut_rn (κ a : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a]
    {C : Set S} (hC : MeasurableSet C) (hκ : κ Cᶜ=0) (ha : a.singularPart κ C=0) :
    a.restrict C=κ.withDensity (a.rnDeriv κ) := by
  nth_rw 1 [←Measure.rnDeriv_add_singularPart a κ]
  rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr ha,add_zero]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (withDensity_absolutelyContinuous _ _ hκ))

theorem fairCarrierTag_sum_meets (H : FairPhysicalTags S J) (κ a b : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b] :
    ∑ j,(fairCarrierTag H κ a j⊓fairCarrierTag H κ b j)=a⊓b := by
  obtain ⟨C,hC,hκ,ha,hb⟩ := fairCarrier_common_cut κ a b
  have hSplit (j : J) :
      fairCarrierTag H κ a j⊓fairCarrierTag H κ b j =
        (κ.withDensity (fairCarrierDensity H κ a j)⊓κ.withDensity (fairCarrierDensity H κ b j))+
        H.singular j • (a.restrict Cᶜ⊓b.restrict Cᶜ) := by
    have he := (Measure.restrict_add_restrict_compl (μ:=fairCarrierTag H κ a j⊓fairCarrierTag H κ b j) hC).symm
    rw [finite_measure_restrict_meet _ _ hC,finite_measure_restrict_meet _ _ hC.compl] at he
    rw [fairCarrierTag_cut_ac H κ a j hC hκ ha,fairCarrierTag_cut_ac H κ b j hC hκ hb,
      fairCarrierTag_cut_singular H κ a j hC hκ ha,fairCarrierTag_cut_singular H κ b j hC hκ hb,
      ←smul_measure_nnreal_inf] at he
    exact he
  have hAC :
      ∑ j,(κ.withDensity (fairCarrierDensity H κ a j)⊓κ.withDensity (fairCarrierDensity H κ b j)) =
        a.restrict C⊓b.restrict C := by
    have hF (j : J) :
        (κ.withDensity (fairCarrierDensity H κ a j)⊓κ.withDensity (fairCarrierDensity H κ b j)) =
          κ.withDensity (fun x=>H.weight j x (min (a.rnDeriv κ x) (b.rnDeriv κ x))) := by
      letI : IsFiniteMeasure (κ.withDensity (fairCarrierDensity H κ a j)) :=
        isFiniteMeasure_of_le a ((withDensity_mono (ae_of_all _ fun x=>H.weight_le j x _)).trans
          (Measure.withDensity_rnDeriv_le a κ))
      rw [finite_measure_density_meet _ (fairCarrierDensity_measurable H κ a j)
        (fairCarrierDensity_measurable H κ b j)]
      congr 1
      funext x
      exact ((H.mono j x).map_min).symm
    have hM (j : J) : Measurable (fun x=>H.weight j x (min (a.rnDeriv κ x) (b.rnDeriv κ x))) :=
      (H.measured j).comp (measurable_id.prodMk ((Measure.measurable_rnDeriv a κ).min
        (Measure.measurable_rnDeriv b κ)))
    simp_rw [hF]
    rw [←Measure.sum_fintype,←withDensity_tsum hM,fairCarrier_cut_rn κ a hC hκ ha,
      fairCarrier_cut_rn κ b hC hκ hb,finite_measure_density_meet _
        (Measure.measurable_rnDeriv a κ) (Measure.measurable_rnDeriv b κ)]
    congr 1
    funext x
    rw [tsum_fintype,Finset.sum_apply]
    exact H.sum_eq x _
  simp_rw [hSplit]
  rw [Finset.sum_add_distrib,hAC,←Finset.sum_smul,H.singular_sum,one_smul,
    ←finite_measure_restrict_meet _ _ hC,←finite_measure_restrict_meet _ _ hC.compl,
    Measure.restrict_add_restrict_compl hC]

#print axioms fairCarrierTag_sum
#print axioms fairCarrierTag_restrict
#print axioms fairCarrierTag_sum_meets
section TaggedObservation
variable [MeasurableSpace J] [MeasurableSingletonClass J]

def fairTagInsert (j : J) (x : S) : J×S := (j,x)

lemma fairTagInsert_measurable (j : J) : Measurable (fairTagInsert (S:=S) j) :=
  measurable_const.prodMk measurable_id

def fairTagSlab (j : J) : Set (J×S) := Prod.fst ⁻¹' {j}

lemma fairTagSlab_measurable (j : J) : MeasurableSet (fairTagSlab (S:=S) j) :=
  measurable_fst (measurableSet_singleton j)

lemma fairTagSlab_disjoint : Pairwise (Disjoint on fairTagSlab (S:=S) (J:=J)) := by
  intro j k hjk
  exact Set.disjoint_left.mpr (fun x hj hk=>hjk (hj.symm.trans hk))

lemma fairTagSlab_iUnion : (⋃ j : J,fairTagSlab (S:=S) j)=univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨x.1,rfl⟩

def fairTaggedLaw (ρ : J→Measure S) : Measure (J×S) :=
  Measure.sum (fun j=>(ρ j).map (fairTagInsert j))

theorem fairTaggedLaw_slab (ρ : J→Measure S) (j : J) :
    (fairTaggedLaw ρ).restrict (fairTagSlab j)=(ρ j).map (fairTagInsert j) := by
  classical
  unfold fairTaggedLaw
  rw [Measure.restrict_sum _ (fairTagSlab_measurable j)]
  have hk (k : J) : ((ρ k).map (fairTagInsert k)).restrict (fairTagSlab j)=
      if k=j then (ρ j).map (fairTagInsert j) else 0 := by
    rw [Measure.restrict_map (fairTagInsert_measurable k) (fairTagSlab_measurable j)]
    by_cases h : k=j
    · subst k
      rw [if_pos rfl]
      rw [show fairTagInsert (S:=S) j ⁻¹' fairTagSlab j=univ by ext x; simp [fairTagInsert,fairTagSlab],
        Measure.restrict_univ]
    · rw [if_neg h]
      rw [show fairTagInsert (S:=S) k ⁻¹' fairTagSlab j=∅ by ext x; simp [fairTagInsert,fairTagSlab,h],
        Measure.restrict_empty,Measure.map_zero]
  ext C hC
  rw [Measure.sum_apply _ hC,tsum_eq_single j]
  · simp only [hk,if_true]
  · intro k hkj
    simp only [hk,if_neg hkj,Measure.coe_zero,Pi.zero_apply]

theorem fairTagLaw_project (ρ : J→Measure S) : (fairTaggedLaw ρ).map Prod.snd=Measure.sum ρ := by
  ext W hW
  rw [Measure.map_apply measurable_snd hW,fairTaggedLaw,Measure.sum_apply _ (measurable_snd hW),
    Measure.sum_apply _ hW]
  congr 1
  funext j
  rw [Measure.map_apply (fairTagInsert_measurable j) (measurable_snd hW)]
  rfl

instance fairTaggedLaw_finite (ρ : J→Measure S) [∀ j,IsFiniteMeasure (ρ j)] :
    IsFiniteMeasure (fairTaggedLaw ρ) := by
  unfold fairTaggedLaw
  rw [Measure.sum_fintype]
  infer_instance

theorem fairTagInsert_map_meet (a b : Measure S) (j : J) :
    (a⊓b).map (fairTagInsert j)=(a.map (fairTagInsert j))⊓(b.map (fairTagInsert j)) := by
  let q := fairTagInsert (S:=S) j
  have hq : Measurable q := fairTagInsert_measurable j
  apply le_antisymm
  · exact le_inf (Measure.map_mono inf_le_left hq) (Measure.map_mono inf_le_right hq)
  · let θ := a.map q⊓b.map q
    have hLeft : θ.map Prod.snd≤a := (Measure.map_mono inf_le_left measurable_snd).trans_eq
      (by rw [Measure.map_map measurable_snd hq,show Prod.snd∘q=id from rfl,Measure.map_id])
    have hRight : θ.map Prod.snd≤b := (Measure.map_mono inf_le_right measurable_snd).trans_eq
      (by rw [Measure.map_map measurable_snd hq,show Prod.snd∘q=id from rfl,Measure.map_id])
    have hEq : (θ.map Prod.snd).map q=θ := by
      rw [Measure.map_map hq measurable_snd]
      have hNull : θ (fairTagSlab j)ᶜ=0 := by
        apply nonpos_iff_eq_zero.mp
        refine (inf_le_left : θ≤a.map q) _ |>.trans_eq ?_
        rw [Measure.map_apply hq (fairTagSlab_measurable j).compl]
        rw [preimage_compl,show q ⁻¹' fairTagSlab j=univ by ext x; simp [q,fairTagInsert,fairTagSlab]]
        simp
      have hAE : q ∘ Prod.snd =ᵐ[θ] id := by
        have h : ∀ᵐ x ∂θ,x∈fairTagSlab j := ae_iff.mpr hNull
        filter_upwards [h] with x hx
        exact Prod.ext (show j=x.1 from hx.symm) rfl
      simpa using Measure.map_congr hAE
    exact hEq.symm.trans_le (Measure.map_mono (le_inf hLeft hRight) hq)

theorem fairTagLaw_meet (a b : J→Measure S) :
    fairTaggedLaw a⊓fairTaggedLaw b=fairTaggedLaw (fun j=>a j⊓b j) := by
  ext C hC
  have hUnion : C = ⋃ j,C∩fairTagSlab j := by rw [←inter_iUnion,fairTagSlab_iUnion,inter_univ]
  have hM (j : J) : MeasurableSet (C∩fairTagSlab j) := hC.inter (fairTagSlab_measurable j)
  have hDisj : Pairwise (Disjoint on fun j=>C∩fairTagSlab j) :=
    fun i j hij=>((fairTagSlab_disjoint (S:=S) (J:=J)) hij).mono inter_subset_right inter_subset_right
  rw [hUnion,measure_iUnion hDisj hM,measure_iUnion hDisj hM]
  congr 1
  funext j
  rw [←Measure.restrict_apply hC,finite_measure_restrict_meet _ _ (fairTagSlab_measurable j),
    fairTaggedLaw_slab a j,fairTaggedLaw_slab b j,←fairTagInsert_map_meet,
    ←fairTaggedLaw_slab (fun j=>a j⊓b j) j,Measure.restrict_apply hC]

def fairCarrierEncoder (H : FairPhysicalTags S J) (κ a : Measure S) : Measure (J×S) :=
  fairTaggedLaw (fairCarrierTag H κ a)

theorem fairCarrierEncoder_recover (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] :
    (fairCarrierEncoder H κ a).map Prod.snd=a := by
  rw [fairCarrierEncoder,fairTagLaw_project,Measure.sum_fintype,fairCarrierTag_sum]

theorem fairCarrierEncoder_restrict (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] {C : Set S} (hC : MeasurableSet C) :
    fairCarrierEncoder H κ (a.restrict C)=(fairCarrierEncoder H κ a).restrict (Prod.snd ⁻¹' C) := by
  unfold fairCarrierEncoder fairTaggedLaw
  rw [Measure.restrict_sum _ (measurable_snd hC)]
  congr 1
  funext j
  rw [Measure.restrict_map (fairTagInsert_measurable j) (measurable_snd hC),
    show fairTagInsert (S:=S) j ⁻¹' (Prod.snd ⁻¹' C)=C from rfl,fairCarrierTag_restrict _ _ _ _ hC]

theorem fairCarrierEncoder_overlap (H : FairPhysicalTags S J) (κ a b : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b] :
    ((fairCarrierEncoder H κ a)⊓(fairCarrierEncoder H κ b)) univ=(a⊓b) univ := by
  have he : ((fairCarrierEncoder H κ a)⊓(fairCarrierEncoder H κ b)).map Prod.snd=a⊓b := by
    rw [fairCarrierEncoder,fairCarrierEncoder,fairTagLaw_meet,fairTagLaw_project,
      Measure.sum_fintype,fairCarrierTag_sum_meets]
  simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] using
    congrArg (fun w : Measure S=>w univ) he

theorem fairCarrierEncoder_isometry (H : FairPhysicalTags S J) (κ a b : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b] :
    overlapDistance (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b)=overlapDistance a b := by
  have hm (c : Measure S) [IsFiniteMeasure c] : fairCarrierEncoder H κ c univ=c univ := by
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] using
      congrArg (fun w : Measure S=>w univ) (fairCarrierEncoder_recover H κ c)
  letI : IsFiniteMeasure (fairCarrierEncoder H κ a) := fairTaggedLaw_finite _
  letI : IsFiniteMeasure (fairCarrierEncoder H κ b) := fairTaggedLaw_finite _
  unfold overlapDistance
  rw [hm a,fairCarrierEncoder_overlap]

#print axioms fairCarrierEncoder_recover
#print axioms fairCarrierEncoder_restrict
#print axioms fairCarrierEncoder_isometry
end TaggedObservation

end PhysicalCarrier


section PhysicalTagRisk
variable {S J : Type*} [MeasurableSpace S] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

theorem fairBinaryRisk_insert_tag (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] (j : J) :
    fairBinaryRisk (a.map (fairTagInsert j)) (b.map (fairTagInsert j))=fairBinaryRisk a b := by
  letI : IsFiniteMeasure (a.map (fairTagInsert j)) := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure (b.map (fairTagInsert j)) := Measure.isFiniteMeasure_map _ _
  rw [fairPriorWeightedMeet_fairRisk,fairPriorWeightedMeet_fairRisk]
  congr 1
  funext t
  unfold fairPriorWeightedMeet
  rw [←Measure.map_smul _ (fairTagInsert_measurable j).aemeasurable,
    ←Measure.map_smul _ (fairTagInsert_measurable j).aemeasurable,←fairTagInsert_map_meet,
    Measure.map_apply (fairTagInsert_measurable j) MeasurableSet.univ,preimage_univ]

theorem fairBinaryRisk_smul_nnreal (c : ℝ≥0) (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    fairBinaryRisk (c • a) (c • b)=(c:ℝ)*fairBinaryRisk a b := by
  rw [fairPriorWeightedMeet_fairRisk,fairPriorWeightedMeet_fairRisk,←intervalIntegral.integral_const_mul]
  congr 1
  funext t
  unfold fairPriorWeightedMeet
  have he (u : ℝ≥0∞) (ρ : Measure S) : u • c • ρ=c • u • ρ := by
    change u • (c:ℝ≥0∞) • ρ=(c:ℝ≥0∞) • u • ρ
    rw [smul_smul,smul_smul,mul_comm]
  rw [he _ a,he _ b,←smul_measure_nnreal_inf,Measure.smul_apply]
  change ((c:ℝ≥0∞)*(((ENNReal.ofReal t • a)⊓(ENNReal.ofReal (1-t) • b)) univ)).toReal=_
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal]

theorem fairTaggedLaw_quadraticRisk (a b : J→Measure S)
    [∀ i,IsFiniteMeasure (a i)] [∀ i,IsFiniteMeasure (b i)] :
    fairBinaryRisk (fairTaggedLaw a) (fairTaggedLaw b)=∑ i,fairBinaryRisk (a i) (b i) := by
  let A := fairTaggedLaw a
  let B := fairTaggedLaw b
  let L := fairBinaryLossMeasure A B
  have hL : L univ=∑ i,L (fairTagSlab i) := by
    rw [←fairTagSlab_iUnion (S:=S) (J:=J),measure_iUnion (fairTagSlab_disjoint (S:=S) (J:=J))
      (fun j=>fairTagSlab_measurable j),tsum_fintype]
  have hR (i : J) : (L (fairTagSlab i)).toReal=fairBinaryRisk (a i) (b i) := by
    rw [←Measure.restrict_apply_univ]
    change ((fairBinaryLossMeasure A B).restrict (fairTagSlab i) univ).toReal=_
    rw [fairBinaryLossMeasure_restrict _ _ (fairTagSlab_measurable i),fairBinaryLossMeasure_mass,
      fairTaggedLaw_slab a i,fairTaggedLaw_slab b i,fairBinaryRisk_insert_tag]
  rw [←fairBinaryLossMeasure_mass]
  change (L univ).toReal=_
  rw [hL,ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl (fun j _=>hR j)
  · exact fun j _=>measure_ne_top L (fairTagSlab j)

theorem fairCarrierEncoder_risk_difference (H : FairPhysicalTags S J) (κ a b : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b] :
    fairBinaryRisk a b-fairBinaryRisk (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b)=
      fairBinaryRisk (κ.withDensity (a.rnDeriv κ)) (κ.withDensity (b.rnDeriv κ))-
        ∑ j,fairBinaryRisk (κ.withDensity (fairCarrierDensity H κ a j))
          (κ.withDensity (fairCarrierDensity H κ b j)) := by
  obtain ⟨C,hC,hκ,ha,hb⟩ := fairCarrier_common_cut κ a b
  have haR := fairCarrier_cut_rn κ a hC hκ ha
  have hbR := fairCarrier_cut_rn κ b hC hκ hb
  have hOld := fairBinaryRisk_partition a b hC
  rw [haR,hbR] at hOld
  have hTag (j : J) : fairBinaryRisk (fairCarrierTag H κ a j) (fairCarrierTag H κ b j) =
      fairBinaryRisk (κ.withDensity (fairCarrierDensity H κ a j))
        (κ.withDensity (fairCarrierDensity H κ b j))+
      (H.singular j : ℝ)*fairBinaryRisk (a.restrict Cᶜ) (b.restrict Cᶜ) := by
    have h := fairBinaryRisk_partition (fairCarrierTag H κ a j) (fairCarrierTag H κ b j) hC
    rw [fairCarrierTag_cut_ac H κ a j hC hκ ha,fairCarrierTag_cut_ac H κ b j hC hκ hb,
      fairCarrierTag_cut_singular H κ a j hC hκ ha,fairCarrierTag_cut_singular H κ b j hC hκ hb,
      fairBinaryRisk_smul_nnreal] at h
    exact h
  have hs : (∑ j, (H.singular j : ℝ))=1 := by exact_mod_cast H.singular_sum
  rw [fairCarrierEncoder,fairCarrierEncoder,fairTaggedLaw_quadraticRisk,hOld]
  simp_rw [hTag]
  rw [Finset.sum_add_distrib,←Finset.sum_mul,hs,one_mul]
  ring

#print axioms fairTaggedLaw_quadraticRisk
#print axioms fairCarrierEncoder_risk_difference
end PhysicalTagRisk

section FairTagMath
set_option maxHeartbeats 500000

/-- A positive-floor log-Lipschitz tag is monotone after multiplying by
its mass. This avoids differentiability assumptions on the tag profile. -/
def fairLogTagMass (r : ℝ→ℝ) (t : ℝ) : ℝ :=
  if 0<t then t*r (Real.log t) else 0

theorem fairLogTagMass_monotone (r : ℝ→ℝ) (L m : ℝ)
    (hL : 0≤L) (hm : L≤m) (hR : ∀ x,m≤r x)
    (hLip : ∀ x y,|r x-r y|≤L*|x-y|) : Monotone (fairLogTagMass r) := by
  intro u t hut
  by_cases hu : 0<u
  · have ht := hu.trans_le hut
    rw [fairLogTagMass,if_pos hu,fairLogTagMass,if_pos ht]
    have hLog : 0≤Real.log t-Real.log u := sub_nonneg.mpr (Real.log_le_log hu hut)
    have hDiff := hLip (Real.log u) (Real.log t)
    have hDiff' : r (Real.log u)-r (Real.log t)≤L*(Real.log t-Real.log u) := by
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm (Real.log u) (Real.log t),abs_of_nonneg hLog] at hDiff
      exact hDiff
    have hBound : u*(Real.log t-Real.log u)≤t-u := by
      rw [←Real.log_div ht.ne' hu.ne']
      calc
        _ ≤ u*(t/u-1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hu)) hu.le
        _ = _ := by field_simp
    have he := mul_le_mul_of_nonneg_left hDiff' hu.le
    have hh := mul_le_mul_of_nonneg_left hBound hL
    have hM := mul_le_mul_of_nonneg_left (hm.trans (hR (Real.log t))) (sub_nonneg.mpr hut)
    calc
      u*r (Real.log u) = u*r (Real.log t)+u*(r (Real.log u)-r (Real.log t)) := by ring
      _ ≤ _ := by nlinarith
  · simp only [fairLogTagMass,if_neg hu]
    split_ifs with ht
    · exact mul_nonneg ht.le (hL.trans (hm.trans (hR _)))
    · rfl

/-- The elementary uniform bound needed for the two physical tag examples. -/
theorem fairPriorLogRatio_bound {t u : ℝ} (ht : 0<t) (hu : 0<u) :
    (t/(t+u))*(1-t/(t+u))*|Real.log t-Real.log u|≤1 := by
  have hSum : 0<t+u := add_pos ht hu
  have hExp : (t/(t+u))*(1-t/(t+u)) = t*u/(t+u)^2 := by
    field_simp
    ring
  rw [hExp]
  rcases le_total u t with h|h
  · have hLog := Real.log_le_log hu h
    rw [abs_of_nonneg (sub_nonneg.mpr hLog),← Real.log_div ht.ne' hu.ne']
    calc
      _ ≤ (t*u/(t+u)^2)*(t/u-1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos ht hu)) (by positivity)
      _ = t*(t-u)/(t+u)^2 := by field_simp
      _ ≤ 1 := by
        apply (div_le_one (by positivity : 0<(t+u)^2)).mpr
        nlinarith [mul_pos ht hu,sq_nonneg u]
  · have hLog := Real.log_le_log ht h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hLog),← Real.log_div hu.ne' ht.ne']
    calc
      _ ≤ (t*u/(t+u)^2)*(u/t-1) := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hu ht)) (by positivity)
      _ = u*(u-t)/(t+u)^2 := by field_simp
      _ ≤ 1 := by
        apply (div_le_one (by positivity : 0<(t+u)^2)).mpr
        nlinarith [mul_pos ht hu,sq_nonneg t]

def fairFiniteTagMix {J : Type*} (p : ℝ) (a b : J→ℝ) (j : J) : ℝ :=
  p*a j+(1-p)*b j

theorem fairFiniteTagMix_ge {J : Type*} {a b : J→ℝ} {p m : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (ha : ∀ j,m≤a j) (hb : ∀ j,m≤b j) (j : J) :
    m≤fairFiniteTagMix p a b j := by
  unfold fairFiniteTagMix
  exact (show m=p*m+(1-p)*m by ring).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left (ha j) hp.1)
      (mul_le_mul_of_nonneg_left (hb j) (sub_nonneg.mpr hp.2)))

/-- Exact conditional variance identity after a finite tag lookup. -/
theorem fairFiniteTagVariance {J : Type*} [Fintype J] {p m : ℝ} (hp : p∈Icc (0:ℝ) 1)
    (hm : 0<m) (a b : J→ℝ) (ha : ∀ j,m≤a j) (hb : ∀ j,m≤b j)
    (haS : ∑ j,a j=1) (hbS : ∑ j,b j=1) :
    p*(1-p)-(∑ j,p*(1-p)*a j*b j/fairFiniteTagMix p a b j) =
      p^2*(1-p)^2*(∑ j,(a j-b j)^2/fairFiniteTagMix p a b j) := by
  have hMixSum : (∑ j,p*(1-p)*((1-p)*a j+p*b j))=p*(1-p) := by
    rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,haS,hbS]
    ring
  have he :
      p*(1-p)-(∑ j,p*(1-p)*a j*b j/fairFiniteTagMix p a b j) =
        (∑ j,p*(1-p)*((1-p)*a j+p*b j))-(∑ j,p*(1-p)*a j*b j/fairFiniteTagMix p a b j) :=
    congrArg (fun x : ℝ=>x-(∑ j,p*(1-p)*a j*b j/fairFiniteTagMix p a b j)) hMixSum.symm
  rw [he,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj := hm.trans_le (fairFiniteTagMix_ge hp ha hb j)
  field_simp [hj.ne']
  unfold fairFiniteTagMix
  ring

/-- Uniform per-row square-score estimate controlled by the log slope
and minimum tag probability. Taking two tags and floor 3/8 gives
the printed constant after the normalization by one half. -/
theorem fairFiniteTagVariance_logBound {J : Type*} [Fintype J]
    {t u m L : ℝ} (ht : 0<t) (hu : 0<u) (hm : 0<m) (hL : 0≤L)
    (a b : J→ℝ) (ha : ∀ j,m≤a j) (hb : ∀ j,m≤b j)
    (haS : ∑ j,a j=1) (hbS : ∑ j,b j=1)
    (hSlope : ∀ j,|a j-b j|≤L*|Real.log t-Real.log u|) :
    let p := t/(t+u)
    ((t+u)/2)*(p*(1-p)-(∑ j,p*(1-p)*a j*b j/fairFiniteTagMix p a b j))≤
      ((t+u)/2)*((Fintype.card J:ℝ)*L^2/m) := by
  let p := t/(t+u)
  have hT : 0<t+u := add_pos ht hu
  have hp : p∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.le hT.le,(div_le_one hT).mpr (by linarith)⟩
  have hp2 : 0≤p*(1-p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hNum (j : J) : (p*(1-p)*|a j-b j|)^2≤L^2 := by
    have hBound := fairPriorLogRatio_bound ht hu
    have hu₁ := mul_le_mul_of_nonneg_left (hSlope j) hp2
    have hu₂ := mul_le_mul_of_nonneg_left hBound hL
    have he : p*(1-p)*|a j-b j|≤L := by change p*(1-p)*|Real.log t-Real.log u|≤1 at hBound; nlinarith
    exact pow_le_pow_left₀ (mul_nonneg hp2 (abs_nonneg _)) he _
  have hTerm (j : J) :
      p^2*(1-p)^2*((a j-b j)^2/fairFiniteTagMix p a b j)≤L^2/m := by
    have hW := fairFiniteTagMix_ge hp ha hb j
    have hW' := hm.trans_le hW
    have h₁ : p^2*(1-p)^2*(a j-b j)^2 ≤ L^2 := by
      have hN := hNum j
      rw [mul_pow,sq_abs,mul_pow] at hN
      exact hN
    calc
      _ = (p^2*(1-p)^2*(a j-b j)^2)/fairFiniteTagMix p a b j := by ring
      _ ≤ L^2/fairFiniteTagMix p a b j := div_le_div_of_nonneg_right h₁ hW'.le
      _ ≤ L^2/m := div_le_div_of_nonneg_left (sq_nonneg _) hm hW
  change ((t+u)/2)*(p*(1-p)-(∑ j,p*(1-p)*a j*b j/fairFiniteTagMix p a b j))≤_
  rw [fairFiniteTagVariance hp hm a b ha hb haS hbS,Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j : J,L^2/m := Finset.sum_le_sum (fun j _=>hTerm j)
    _ = _ := by simp; ring

#print axioms fairLogTagMass_monotone
#print axioms fairFiniteTagVariance
#print axioms fairFiniteTagVariance_logBound
end FairTagMath

section PhysicalLogTagCalibration
variable {S J : Type*} [MeasurableSpace S] [Fintype J] [Nonempty J]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
open scoped ENNReal NNReal

/-- The positive density unit is allowed to vary measurably along the
carrier. This is what removes the weights of the countable controller
on the individual chosen rows. -/
def fairPhysicalLogWeight (r : J→S→ℝ→ℝ) (c : S→ℝ)
    (j : J) (x : S) (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t=∞ then ∞ else ENNReal.ofReal (fairLogTagMass (fun q=>r j x (c x+q)) t.toReal)

theorem fairPhysicalLogWeight_ofReal (r : J→S→ℝ→ℝ) (c : S→ℝ)
    (j : J) (x : S) {t : ℝ} (ht : 0≤t) :
    fairPhysicalLogWeight r c j x (ENNReal.ofReal t) =
      ENNReal.ofReal (t*r j x (c x+Real.log t)) := by
  unfold fairPhysicalLogWeight
  rw [if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht]
  rcases eq_or_lt_of_le ht with h|h
  · rw [←h]
    simp [fairLogTagMass]
  · simp only [fairLogTagMass,if_pos h]

theorem fairPhysicalLogWeight_measurable (r : J→S→ℝ→ℝ) (c : S→ℝ)
    (hr : ∀ j,Measurable (uncurry (r j))) (hc : Measurable c) (j : J) :
    Measurable (uncurry (fairPhysicalLogWeight r c j)) := by
  change Measurable (fun s : S×ℝ≥0∞=>if s.2=∞ then ∞ else
    ENNReal.ofReal (fairLogTagMass (fun q=>r j s.1 (c s.1+q)) s.2.toReal))
  refine Measurable.ite (measurable_snd (measurableSet_singleton ∞)) measurable_const ?_
  have hm : Measurable (fun s : S×ℝ≥0∞=>s.2.toReal) := ENNReal.measurable_toReal.comp measurable_snd
  have hLog : Measurable (fun s : S×ℝ≥0∞=>Real.log s.2.toReal) := Real.measurable_log.comp hm
  have he : Measurable (fun s : S×ℝ≥0∞=>r j s.1 (c s.1+Real.log s.2.toReal)) :=
    (hr j).comp (measurable_fst.prodMk ((hc.comp measurable_fst).add hLog))
  exact (Measurable.ite (measurableSet_lt measurable_const hm) (hm.mul he) measurable_const).ennreal_ofReal

theorem fairPhysicalLogWeight_sum (r : J→S→ℝ→ℝ) (c : S→ℝ)
    (hN : ∀ j x t,0≤r j x t) (hSum : ∀ x t,∑ j,r j x t=1) (x : S) (t : ℝ≥0∞) :
    ∑ j,fairPhysicalLogWeight r c j x t=t := by
  by_cases ht : t=∞
  · rw [ht]
    simp only [fairPhysicalLogWeight,if_pos rfl]
    exact top_unique (Finset.single_le_sum (f:=fun _ : J=>(∞:ℝ≥0∞))
      (fun _ _=>zero_le) (Finset.mem_univ (Classical.choice ‹Nonempty J›)))
  · have ht' := ENNReal.ofReal_toReal ht
    calc
      _ = ∑ j,ENNReal.ofReal (t.toReal*r j x (c x+Real.log t.toReal)) := by
        exact Finset.sum_congr rfl fun j _=>by
          rw [←ht',fairPhysicalLogWeight_ofReal r c j x ENNReal.toReal_nonneg,ht']
      _ = _ := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg ENNReal.toReal_nonneg (hN j x _)),
          ←Finset.mul_sum,hSum,mul_one,ht']

theorem fairPhysicalLogWeight_mono (r : J→S→ℝ→ℝ) (c : S→ℝ) (L m : ℝ)
    (hL : 0≤L) (hm : L≤m) (hmn : ∀ j x t,m≤r j x t)
    (hLip : ∀ j x t u,|r j x t-r j x u|≤L*|t-u|) (j : J) (x : S) :
    Monotone (fairPhysicalLogWeight r c j x) := by
  intro t u h
  by_cases hu : u=∞
  · simp [fairPhysicalLogWeight,hu]
  have ht : t≠∞ := ne_top_of_le_ne_top hu h
  rw [fairPhysicalLogWeight,if_neg ht,fairPhysicalLogWeight,if_neg hu]
  apply ENNReal.ofReal_le_ofReal
  have hM := fairLogTagMass_monotone (fun q=>r j x (c x+q)) L m hL hm (fun q=>hmn j x _)
    (fun v w=>by simpa only [add_sub_add_left_eq_sub] using hLip j x (c x+v) (c x+w))
  exact hM (ENNReal.toReal_mono hu h)

def FairPhysicalTags.ofLogProfile (r : J→S→ℝ→ℝ) (c : S→ℝ)
    (hr : ∀ j,Measurable (uncurry (r j))) (hc : Measurable c)
    (L m : ℝ) (hL : 0≤L) (hm : L≤m) (hF : ∀ j x t,m≤r j x t)
    (hLip : ∀ j x t u,|r j x t-r j x u|≤L*|t-u|)
    (hSum : ∀ x t,∑ j,r j x t=1) (w : J→ℝ≥0) (hw : ∑ j,w j=1) :
    FairPhysicalTags S J :=
  ⟨fairPhysicalLogWeight r c,fairPhysicalLogWeight_measurable r c hr hc,
    fairPhysicalLogWeight_sum r c (fun j x t=>hL.trans (hm.trans (hF j x t))) hSum,
    fairPhysicalLogWeight_mono r c L m hL hm hF hLip,w,hw⟩

#print axioms FairPhysicalTags.ofLogProfile
end PhysicalLogTagCalibration

section FairBinaryDensityReadout
variable {S : Type*} [MeasurableSpace S]

/-- The fair risk of two finite densities against an actual shared reference.
Zero-density observations remain literal zero rather than an added null state. -/
theorem fairBinaryRisk_common_density (β : Measure S) [IsFiniteMeasure β]
    (t u : S→ℝ) (ht : Measurable t) (hu : Measurable u)
    (ht₀ : ∀ x,0≤t x) (hu₀ : ∀ x,0≤u x)
    (htI : Integrable t β) (huI : Integrable u β) :
    fairBinaryRisk (β.withDensity (fun x=>ENNReal.ofReal (t x)))
      (β.withDensity (fun x=>ENNReal.ofReal (u x))) =
        (∫ x,t x*u x/(t x+u x) ∂β)/2 := by
  let a := β.withDensity (fun x=>ENNReal.ofReal (t x))
  let b := β.withDensity (fun x=>ENNReal.ofReal (u x))
  let w := fun x=>t x+u x
  let q := fun x=>t x/w x
  letI : IsFiniteMeasure a := isFiniteMeasure_withDensity_ofReal htI.2
  letI : IsFiniteMeasure b := isFiniteMeasure_withDensity_ofReal huI.2
  have hw : Measurable w := ht.add hu
  have hq : Measurable q := ht.div hw
  have hqB (x : S) : q x∈Icc (0:ℝ) 1 := by
    have hN : 0≤w x := add_nonneg (ht₀ x) (hu₀ x)
    refine ⟨div_nonneg (ht₀ x) hN,?_⟩
    rcases eq_or_lt_of_le hN with hz|hz
    · simp [q,←hz]
    change t x/w x≤1
    exact (div_le_one hz).mpr (le_add_of_nonneg_right (hu₀ x))
  have hW : a+b=β.withDensity (fun x=>ENNReal.ofReal (w x)) := by
    rw [←withDensity_add_left ht.ennreal_ofReal]
    congr 1
    funext x
    exact (ENNReal.ofReal_add (ht₀ x) (hu₀ x)).symm
  have hQt (x : S) : w x*q x=t x := by
    by_cases h0 : w x=0
    · have ht0 : t x=0 := by dsimp [w] at h0; linarith [ht₀ x,hu₀ x]
      simp [h0,ht0]
    · exact mul_div_cancel₀ _ h0
  have hQR : (a+b).withDensity (fun x=>ENNReal.ofReal (q x))=a := by
    rw [hW,←withDensity_mul _ hw.ennreal_ofReal hq.ennreal_ofReal]
    change β.withDensity ((fun x=>ENNReal.ofReal (w x))*(fun x=>ENNReal.ofReal (q x)))=a
    congr 1
    funext x
    change ENNReal.ofReal (w x)*ENNReal.ofReal (q x)=ENNReal.ofReal (t x)
    rw [←ENNReal.ofReal_mul (add_nonneg (ht₀ x) (hu₀ x)),hQt]
  have hEq : fairBinaryPosterior a b =ᵐ[a+b] q := by
    have hh := Measure.rnDeriv_withDensity (a+b) hq.ennreal_ofReal
    rw [hQR] at hh
    filter_upwards [hh] with x hx
    change (min (a.rnDeriv (a+b) x) 1).toReal=q x
    rw [hx,min_eq_left (by simpa using ENNReal.ofReal_le_ofReal (hqB x).2),
      ENNReal.toReal_ofReal (hqB x).1]
  change fairBinaryRisk a b=_
  unfold fairBinaryRisk
  rw [integral_congr_ae (hEq.mono (fun _ hx=>congrArg (fun s : ℝ=>s*(1-s)) hx)),hW]
  have h := integral_withDensity_eq_integral_toReal_smul (μ:=β)
      (f:=fun x=>ENNReal.ofReal (w x)) hw.ennreal_ofReal
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) (fun x=>q x*(1-q x))
  rw [h]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (ENNReal.ofReal (w x)).toReal*(q x*(1-q x))=t x*u x/(t x+u x)
  rw [ENNReal.toReal_ofReal (add_nonneg (ht₀ x) (hu₀ x))]
  by_cases h0 : w x=0
  · have he : t x+u x=0 := h0
    simp [he]
  · change w x*((t x/w x)*(1-t x/w x))=t x*u x/w x
    have e : w x=t x+u x := rfl
    field_simp
    nlinarith [congrArg (fun z=>z*t x) e]

#print axioms fairBinaryRisk_common_density
end FairBinaryDensityReadout

section ActualTagGainBound
variable {S J : Type*} [MeasurableSpace S] [Fintype J]
variable [MeasurableSpace J] [MeasurableSingletonClass J] [Nonempty J]
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

lemma fairPositiveRN_integrable (a κ : Measure S) [IsFiniteMeasure a] :
    Integrable (fun x=>(a.rnDeriv κ x).toReal) κ := by
  simpa only [IntegrableOn,Measure.restrict_univ] using
    (Measure.integrableOn_toReal_rnDeriv (μ:=a) (ν:=κ) (s:=univ) (measure_ne_top a univ))

def fairTwoDensityEnergy (t u : ℝ) : ℝ := t*u/(t+u)

lemma fairTwoDensityEnergy_bounds {t u : ℝ} (ht : 0≤t) (hu : 0≤u) :
    fairTwoDensityEnergy t u∈Icc (0:ℝ) t := by
  have hs := add_nonneg ht hu
  refine ⟨div_nonneg (mul_nonneg ht hu) hs,?_⟩
  rcases eq_or_lt_of_le hs with h|h
  · unfold fairTwoDensityEnergy
    rwa [←h,div_zero]
  · exact (div_le_iff₀ h).mpr (by nlinarith [sq_nonneg t])

lemma fairTwoDensityEnergy_integrable (κ : Measure S) {t u : S→ℝ}
    (ht : Measurable t) (hu : Measurable u) (ht₀ : ∀ x,0≤t x) (hu₀ : ∀ x,0≤u x)
    (hit : Integrable t κ) :
    Integrable (fun x=>fairTwoDensityEnergy (t x) (u x)) κ := by
  have hm : Measurable (fun x=>fairTwoDensityEnergy (t x) (u x)) := (ht.mul hu).div (ht.add hu)
  apply Integrable.mono' hit hm.aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    simp only [Real.norm_eq_abs,abs_of_nonneg (fairTwoDensityEnergy_bounds (ht₀ x) (hu₀ x)).1]
    exact (fairTwoDensityEnergy_bounds (ht₀ x) (hu₀ x)).2

lemma fairTagDensity_toReal (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] (j : J) :
    κ.withDensity (fun x=>ENNReal.ofReal ((fairCarrierDensity H κ a j x).toReal))=
      κ.withDensity (fairCarrierDensity H κ a j) := by
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top a κ] with x hx
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hx.ne (H.weight_le j x _))

lemma fairTagDensity_integrable (H : FairPhysicalTags S J) (κ a : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] (j : J) :
    Integrable (fun x=>(fairCarrierDensity H κ a j x).toReal) κ := by
  apply Integrable.mono' (fairPositiveRN_integrable a κ)
    (ENNReal.measurable_toReal.comp (fairCarrierDensity_measurable H κ a j)).aestronglyMeasurable
  filter_upwards [Measure.rnDeriv_lt_top a κ] with x hx
  change |(fairCarrierDensity H κ a j x).toReal| ≤ _
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hx.ne (H.weight_le j x _)

lemma fairCarrierEncoder_risk_integral (H : FairPhysicalTags S J) (κ a b : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b] :
    fairBinaryRisk a b-fairBinaryRisk (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) =
    (∫ x,(fairTwoDensityEnergy (a.rnDeriv κ x).toReal (b.rnDeriv κ x).toReal-
      ∑ j, fairTwoDensityEnergy (fairCarrierDensity H κ a j x).toReal
        (fairCarrierDensity H κ b j x).toReal) ∂κ)/2 := by
  rw [fairCarrierEncoder_risk_difference]
  let α := fun x=>(a.rnDeriv κ x).toReal
  let β := fun x=>(b.rnDeriv κ x).toReal
  let A := fun j x=>(fairCarrierDensity H κ a j x).toReal
  let B := fun j x=>(fairCarrierDensity H κ b j x).toReal
  have ha : κ.withDensity (fun x=>ENNReal.ofReal (α x))=κ.withDensity (a.rnDeriv κ) :=
    withDensity_congr_ae ((Measure.rnDeriv_ne_top a κ).mono fun _ h=>ENNReal.ofReal_toReal h)
  have hb : κ.withDensity (fun x=>ENNReal.ofReal (β x))=κ.withDensity (b.rnDeriv κ) :=
    withDensity_congr_ae ((Measure.rnDeriv_ne_top b κ).mono fun _ h=>ENNReal.ofReal_toReal h)
  have hmeasA (j : J) : Measurable (A j) := (fairCarrierDensity_measurable H κ a j).ennreal_toReal
  have hmeasB (j : J) : Measurable (B j) := (fairCarrierDensity_measurable H κ b j).ennreal_toReal
  have hmeasa : Measurable α := (Measure.measurable_rnDeriv a κ).ennreal_toReal
  have hmeasb : Measurable β := (Measure.measurable_rnDeriv b κ).ennreal_toReal
  have hh (j : J) : fairBinaryRisk (κ.withDensity (fairCarrierDensity H κ a j))
       (κ.withDensity (fairCarrierDensity H κ b j)) =
        (∫ x,fairTwoDensityEnergy (A j x) (B j x) ∂κ)/2 := by
    rw [←fairTagDensity_toReal H κ a j,←fairTagDensity_toReal H κ b j,
      fairBinaryRisk_common_density κ (A j) (B j) (hmeasA j) (hmeasB j)
        (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg)
        (fairTagDensity_integrable H κ a j) (fairTagDensity_integrable H κ b j)]
    rfl
  have hi : Integrable (fun x=>fairTwoDensityEnergy (α x) (β x)) κ :=
    fairTwoDensityEnergy_integrable κ hmeasa hmeasb (fun _=>ENNReal.toReal_nonneg)
      (fun _=>ENNReal.toReal_nonneg) (fairPositiveRN_integrable a κ)
  have hi' (j : J) : Integrable (fun x=>fairTwoDensityEnergy (A j x) (B j x)) κ :=
    fairTwoDensityEnergy_integrable κ (hmeasA j) (hmeasB j) (fun _=>ENNReal.toReal_nonneg)
      (fun _=>ENNReal.toReal_nonneg) (fairTagDensity_integrable H κ a j)
  rw [←ha,←hb,fairBinaryRisk_common_density κ α β hmeasa hmeasb
    (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg)
    (fairPositiveRN_integrable a κ) (fairPositiveRN_integrable b κ)]
  simp_rw [hh]
  change (∫ x,fairTwoDensityEnergy (α x) (β x) ∂κ)/2-
      ∑ j,(∫ x,fairTwoDensityEnergy (A j x) (B j x) ∂κ)/2 =
    (∫ x,fairTwoDensityEnergy (α x) (β x)-
      (∑ j,fairTwoDensityEnergy (A j x) (B j x)) ∂κ)/2
  rw [integral_sub hi (integrable_finset_sum _ (fun j _=>hi' j)),
    integral_finset_sum _ (fun j _=>hi' j),←Finset.sum_div,←sub_div]

theorem fairRealTags_pointwise_gain {t u m L : ℝ} (ht : 0≤t) (hu : 0≤u)
    (hm : 0<m) (hL : 0≤L) (a b : J→ℝ) (ha : ∀ j,m≤a j) (hb : ∀ j,m≤b j)
    (haS : ∑ j,a j=1) (hbS : ∑ j,b j=1)
    (hS : ∀ j,|a j-b j|≤L*|Real.log t-Real.log u|) :
    fairTwoDensityEnergy t u-∑ j, fairTwoDensityEnergy (t*a j) (u*b j) ≤
      (t+u)*((Fintype.card J:ℝ)*L^2/m) := by
  rcases eq_or_lt_of_le ht with ht|ht
  · rw [←ht]
    simp only [fairTwoDensityEnergy,zero_mul,zero_div,Finset.sum_const_zero,sub_zero,zero_add]
    positivity
  rcases eq_or_lt_of_le hu with hu|hu
  · rw [←hu]
    simp only [fairTwoDensityEnergy,mul_zero,zero_mul,zero_div,Finset.sum_const_zero,sub_zero,add_zero]
    positivity
  let p := t/(t+u)
  have hS' : 0<t+u := add_pos ht hu
  have hp : p∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.le hS'.le,(div_le_one hS').mpr (le_add_of_nonneg_right hu.le)⟩
  have hFirst : fairTwoDensityEnergy t u=(t+u)*(p*(1-p)) := by
    unfold fairTwoDensityEnergy p
    field_simp
    ring
  have hOne (j : J) : fairTwoDensityEnergy (t*a j) (u*b j) =
      (t+u)*(p*(1-p)*a j*b j/fairFiniteTagMix p a b j) := by
    have hm' := hm.trans_le (fairFiniteTagMix_ge hp ha hb j)
    rw [show fairFiniteTagMix p a b j = (t*a j+u*b j)/(t+u) by
      unfold fairFiniteTagMix p
      field_simp
      ring]
    unfold fairTwoDensityEnergy p
    field_simp
    ring
  have hh := fairFiniteTagVariance_logBound ht hu hm hL a b ha hb haS hbS hS
  change (t+u)/2*(p*(1-p)-(∑ j,p*(1-p)*a j*b j/fairFiniteTagMix p a b j))≤_ at hh
  simp_rw [hFirst,hOne,←Finset.mul_sum,←mul_sub]
  linarith

theorem fairCarrierLog_encoder_gain_bound
    (r : J→S→ℝ→ℝ) (c : S→ℝ) (hr : ∀ j,Measurable (uncurry (r j))) (hc : Measurable c)
    (L m : ℝ) (hL : 0≤L) (hm : 0<m) (hmL : L≤m) (hF : ∀ j x t,m≤r j x t)
    (hLip : ∀ j x t u,|r j x t-r j x u|≤L*|t-u|)
    (hSum : ∀ x t,∑ j,r j x t=1) (w : J→ℝ≥0) (hw : ∑ j,w j=1)
    (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b] :
    let H := FairPhysicalTags.ofLogProfile r c hr hc L m hL hmL hF hLip hSum w hw
    fairBinaryRisk a b-fairBinaryRisk (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) ≤
      (((Fintype.card J:ℝ)*L^2/m)/2)*((a univ).toReal+(b univ).toReal) := by
  let H := FairPhysicalTags.ofLogProfile r c hr hc L m hL hmL hF hLip hSum w hw
  let A := fun x=>(a.rnDeriv κ x).toReal
  let B := fun x=>(b.rnDeriv κ x).toReal
  let f := fun x=>fairTwoDensityEnergy (A x) (B x)-
      ∑ j,fairTwoDensityEnergy (fairCarrierDensity H κ a j x).toReal (fairCarrierDensity H κ b j x).toReal
  let K := (Fintype.card J:ℝ)*L^2/m
  have ha : Integrable A κ := fairPositiveRN_integrable a κ
  have hb : Integrable B κ := fairPositiveRN_integrable b κ
  have hi : Integrable f κ :=
    (fairTwoDensityEnergy_integrable κ (Measure.measurable_rnDeriv a κ).ennreal_toReal
      (Measure.measurable_rnDeriv b κ).ennreal_toReal (fun _=>ENNReal.toReal_nonneg)
      (fun _=>ENNReal.toReal_nonneg) ha).sub
      (integrable_finset_sum _ fun j _=>fairTwoDensityEnergy_integrable κ
        (fairCarrierDensity_measurable H κ a j).ennreal_toReal (fairCarrierDensity_measurable H κ b j).ennreal_toReal
        (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg) (fairTagDensity_integrable H κ a j))
  have hOne : ∀ᵐ x ∂κ,f x≤K*(A x+B x) := by
    filter_upwards [Measure.rnDeriv_ne_top a κ,Measure.rnDeriv_ne_top b κ] with x ha' hb'
    let α := fun j=>r j x (c x+Real.log (A x))
    let β := fun j=>r j x (c x+Real.log (B x))
    have hα (j : J) : (fairCarrierDensity H κ a j x).toReal=A x*α j := by
      change (fairPhysicalLogWeight r c j x (a.rnDeriv κ x)).toReal=_
      rw [←ENNReal.ofReal_toReal ha',fairPhysicalLogWeight_ofReal r c j x ENNReal.toReal_nonneg,
        ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hm.le.trans (hF j x _)))]
    have hβ (j : J) : (fairCarrierDensity H κ b j x).toReal=B x*β j := by
      change (fairPhysicalLogWeight r c j x (b.rnDeriv κ x)).toReal=_
      rw [←ENNReal.ofReal_toReal hb',fairPhysicalLogWeight_ofReal r c j x ENNReal.toReal_nonneg,
        ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hm.le.trans (hF j x _)))]
    have hS (j : J) : |α j-β j|≤L*|Real.log (A x)-Real.log (B x)| := by
      simpa only [α,β,add_sub_add_left_eq_sub] using hLip j x (c x+Real.log (A x)) (c x+Real.log (B x))
    change fairTwoDensityEnergy (A x) (B x)-∑ j,fairTwoDensityEnergy
      (fairCarrierDensity H κ a j x).toReal (fairCarrierDensity H κ b j x).toReal ≤_
    simp_rw [hα,hβ]
    rw [mul_comm K]
    exact fairRealTags_pointwise_gain ENNReal.toReal_nonneg ENNReal.toReal_nonneg hm hL α β
      (fun j=>hF j x _) (fun j=>hF j x _) (hSum x _) (hSum x _) hS
  have hK : 0≤K := by dsimp [K]; positivity
  have hInt : (∫ x,f x ∂κ) ≤ K*((∫ x,A x ∂κ)+(∫ x,B x ∂κ)) := by
    have h := integral_mono_ae hi ((ha.add hb).const_mul K) hOne
    simpa only [Pi.add_apply,integral_const_mul,integral_add ha hb] using h
  have hBound (v : Measure S) [IsFiniteMeasure v] :
      (∫ x,(v.rnDeriv κ x).toReal ∂κ)≤(v univ).toReal := by
    rw [Measure.integral_toReal_rnDeriv']
    exact sub_le_self _ ENNReal.toReal_nonneg
  change fairBinaryRisk a b-fairBinaryRisk (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) ≤_
  rw [fairCarrierEncoder_risk_integral]
  change (∫ x,f x ∂κ)/2≤K/2*((a univ).toReal+(b univ).toReal)
  have he := hInt.trans (mul_le_mul_of_nonneg_left (add_le_add (hBound a) (hBound b)) hK)
  linarith

#print axioms fairCarrierEncoder_risk_integral
#print axioms fairCarrierLog_encoder_gain_bound
end ActualTagGainBound

section FairVariableTagBudget
variable {S J : Type*} [MeasurableSpace S] [Fintype J]
variable [MeasurableSpace J] [MeasurableSingletonClass J] [Nonempty J]
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

/-- Integrate the square-score cap against the original two laws, with
the actual density-dependent local slope. The singular complement is
untouched by quadratic gain and is not charged any extra cost. -/
theorem fairCarrierLog_encoder_variable_gain_bound
    (r : J→S→ℝ→ℝ) (c : S→ℝ) (hr : ∀ j,Measurable (uncurry (r j))) (hc : Measurable c)
    (L m : ℝ) (hL : 0≤L) (hm : 0<m) (hmL : L≤m) (hF : ∀ j x t,m≤r j x t)
    (ℓ : S→ℝ) (hℓ : Measurable ℓ) (hℓB : ∀ x,ℓ x∈Icc (0:ℝ) L)
    (hLip : ∀ j x t u,|r j x t-r j x u|≤ℓ x*|t-u|)
    (hSum : ∀ x t,∑ j,r j x t=1) (w : J→ℝ≥0) (hw : ∑ j,w j=1)
    (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b] :
    let hLip' (j : J) (x : S) (t u : ℝ) :
        |r j x t-r j x u|≤L*|t-u| := (hLip j x t u).trans
          (mul_le_mul_of_nonneg_right (hℓB x).2 (abs_nonneg _))
    let H := FairPhysicalTags.ofLogProfile r c hr hc L m hL hmL hF hLip' hSum w hw
    let K := fun x=>(Fintype.card J:ℝ)*(ℓ x)^2/m
    fairBinaryRisk a b-fairBinaryRisk (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) ≤
      ((∫ x,K x ∂a)+(∫ x,K x ∂b))/2 := by
  let hLip' (j : J) (x : S) (t u : ℝ) :
      |r j x t-r j x u|≤L*|t-u| := (hLip j x t u).trans
        (mul_le_mul_of_nonneg_right (hℓB x).2 (abs_nonneg _))
  let H := FairPhysicalTags.ofLogProfile r c hr hc L m hL hmL hF hLip' hSum w hw
  let A := fun x=>(a.rnDeriv κ x).toReal
  let B := fun x=>(b.rnDeriv κ x).toReal
  let f := fun x=>fairTwoDensityEnergy (A x) (B x)-
      ∑ j,fairTwoDensityEnergy (fairCarrierDensity H κ a j x).toReal (fairCarrierDensity H κ b j x).toReal
  let K := fun x=>(Fintype.card J:ℝ)*(ℓ x)^2/m
  let K₀ := (Fintype.card J:ℝ)*L^2/m
  have hK : Measurable K := (measurable_const.mul (hℓ.pow_const _)).div_const _
  have hK₀ (x : S) : 0≤K x := by dsimp [K]; positivity
  have hKB (x : S) : K x≤K₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hℓB x).1 (hℓB x).2 _) (by positivity)) hm.le
  have ha : Integrable A κ := fairPositiveRN_integrable a κ
  have hb : Integrable B κ := fairPositiveRN_integrable b κ
  have hi : Integrable f κ :=
    (fairTwoDensityEnergy_integrable κ (Measure.measurable_rnDeriv a κ).ennreal_toReal
      (Measure.measurable_rnDeriv b κ).ennreal_toReal (fun _=>ENNReal.toReal_nonneg)
      (fun _=>ENNReal.toReal_nonneg) ha).sub
      (integrable_finsetSum _ fun j _=>fairTwoDensityEnergy_integrable κ
        (fairCarrierDensity_measurable H κ a j).ennreal_toReal (fairCarrierDensity_measurable H κ b j).ennreal_toReal
        (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg) (fairTagDensity_integrable H κ a j))
  have hOne : ∀ᵐ x ∂κ,f x≤K x*(A x+B x) := by
    filter_upwards [Measure.rnDeriv_ne_top a κ,Measure.rnDeriv_ne_top b κ] with x ha' hb'
    let α := fun j=>r j x (c x+Real.log (A x))
    let β := fun j=>r j x (c x+Real.log (B x))
    have hα (j : J) : (fairCarrierDensity H κ a j x).toReal=A x*α j := by
      change (fairPhysicalLogWeight r c j x (a.rnDeriv κ x)).toReal=_
      rw [←ENNReal.ofReal_toReal ha',fairPhysicalLogWeight_ofReal r c j x ENNReal.toReal_nonneg,
        ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hm.le.trans (hF j x _)))]
    have hβ (j : J) : (fairCarrierDensity H κ b j x).toReal=B x*β j := by
      change (fairPhysicalLogWeight r c j x (b.rnDeriv κ x)).toReal=_
      rw [←ENNReal.ofReal_toReal hb',fairPhysicalLogWeight_ofReal r c j x ENNReal.toReal_nonneg,
        ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hm.le.trans (hF j x _)))]
    have hS (j : J) : |α j-β j|≤ℓ x*|Real.log (A x)-Real.log (B x)| := by
      simpa only [α,β,add_sub_add_left_eq_sub] using hLip j x (c x+Real.log (A x)) (c x+Real.log (B x))
    change fairTwoDensityEnergy (A x) (B x)-∑ j,fairTwoDensityEnergy
      (fairCarrierDensity H κ a j x).toReal (fairCarrierDensity H κ b j x).toReal ≤_
    simp_rw [hα,hβ]
    rw [mul_comm (K x)]
    exact fairRealTags_pointwise_gain ENNReal.toReal_nonneg ENNReal.toReal_nonneg hm (hℓB x).1 α β
      (fun j=>hF j x _) (fun j=>hF j x _) (hSum x _) (hSum x _) hS
  have hIntegrable (v : Measure S) [IsFiniteMeasure v] :
      Integrable (fun x=>K x*(v.rnDeriv κ x).toReal) κ := by
    refine Integrable.mono' ((fairPositiveRN_integrable v κ).const_mul K₀)
      (hK.mul (Measure.measurable_rnDeriv v κ).ennreal_toReal).aestronglyMeasurable (ae_of_all _ ?_)
    intro x
    change ‖K x*(v.rnDeriv κ x).toReal‖ ≤ K₀*(v.rnDeriv κ x).toReal
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hK₀ x) ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_right (hKB x) ENNReal.toReal_nonneg
  have hBound (v : Measure S) [IsFiniteMeasure v] :
      (∫ x,K x*(v.rnDeriv κ x).toReal ∂κ)≤∫ x,K x ∂v := by
    have h := integral_withDensity_eq_integral_toReal_smul (μ:=κ)
      (Measure.measurable_rnDeriv v κ) (Measure.rnDeriv_lt_top v κ) K
    rw [show (fun x=>K x*(v.rnDeriv κ x).toReal)=(fun x=>(v.rnDeriv κ x).toReal • K x) from
      funext (fun x=>by rw [smul_eq_mul,mul_comm]),← h]
    have hv : Integrable K v :=
      integrable_const K₀ |>.mono' hK.aestronglyMeasurable (ae_of_all _ fun x=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (hK₀ x)]; exact hKB x)
    exact integral_mono_measure (Measure.withDensity_rnDeriv_le v κ) (ae_of_all _ hK₀) hv
  have hS : Integrable (fun x=>K x*(A x+B x)) κ := by
    simp_rw [mul_add]
    exact (hIntegrable a).add (hIntegrable b)
  change fairBinaryRisk a b-fairBinaryRisk (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) ≤_
  rw [fairCarrierEncoder_risk_integral]
  change (∫ x,f x ∂κ)/2≤_
  have hh := integral_mono_ae hi hS hOne
  have hh' : (∫ x,f x ∂κ) ≤ (∫ x,K x ∂a)+(∫ x,K x ∂b) := by
    apply hh.trans
    simp_rw [mul_add]
    rw [integral_add (hIntegrable a) (hIntegrable b)]
    exact add_le_add (hBound a) (hBound b)
  exact div_le_div_of_nonneg_right hh' (by norm_num)

#print axioms fairCarrierLog_encoder_variable_gain_bound
end FairVariableTagBudget

section FairTagProfiles

def fairTagClip (u x : ℝ) : ℝ := min u (max 0 x)

lemma fairTagClip_mono (u : ℝ) : Monotone (fairTagClip u) :=
  fun _ _ h=>min_le_min le_rfl (max_le_max le_rfl h)

lemma fairTagClip_abs_le (u x y : ℝ) : |fairTagClip u x-fairTagClip u y|≤|x-y| := by
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (by
      rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]))

lemma fairTagClip_eq {u x : ℝ} (h₀ : 0≤x) (h₁ : x≤u) : fairTagClip u x=x := by
  simp [fairTagClip,max_eq_right h₀,min_eq_right h₁]

lemma fairTagClip_nonneg {u : ℝ} (hu : 0≤u) (x : ℝ) : 0≤fairTagClip u x :=
  le_min hu (le_max_left _ _)

lemma fairTagClip_top (u x : ℝ) : fairTagClip u x≤u := min_le_left _ _

def fairGridPhase (d : ℕ) (x : ℝ) : ℝ := fairTagClip ((d:ℝ)-1) x

/-- Piecewise linear interpolation of the successive simplex vertices,
with a uniform positive floor.  Outside the phase interval it is constant. -/
def fairGridTag (d : ℕ) (ζ : ℝ) (x : ℝ) (j : Fin d) : ℝ :=
  ζ/(d:ℝ)+(1-ζ)*(fairTagClip 1 ((j:ℝ)+1-fairGridPhase d x)-
    fairTagClip 1 ((j:ℝ)-fairGridPhase d x))

theorem fairGridTag_floor {d : ℕ} {ζ : ℝ} (hζ : ζ≤1) (x : ℝ) (j : Fin d) :
    ζ/(d:ℝ)≤fairGridTag d ζ x j := by
  unfold fairGridTag
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hζ) (sub_nonneg.mpr
      ((fairTagClip_mono 1) (by linarith))))

theorem fairGridTag_abs_le {d : ℕ} {ζ : ℝ} (hζ : ζ∈Icc (0:ℝ) 1)
    (x y : ℝ) (j : Fin d) : |fairGridTag d ζ x j-fairGridTag d ζ y j|≤2*|x-y| := by
  let X := fairGridPhase d x
  let Y := fairGridPhase d y
  let v := (j:ℝ)
  have hStep (s : ℝ) : |fairTagClip 1 (s-X)-fairTagClip 1 (s-Y)|≤|x-y| := by
    refine (fairTagClip_abs_le _ _ _).trans ?_
    rw [show (s-X)-(s-Y)=Y-X by ring,abs_sub_comm Y X]
    exact fairTagClip_abs_le _ _ _
  have hEq : fairGridTag d ζ x j-fairGridTag d ζ y j =
      (1-ζ)*((fairTagClip 1 (v+1-X)-fairTagClip 1 (v+1-Y))-
        (fairTagClip 1 (v-X)-fairTagClip 1 (v-Y))) := by
    unfold fairGridTag
    dsimp [v,X,Y]
    ring
  rw [hEq,abs_mul,abs_of_nonneg (sub_nonneg.mpr hζ.2)]
  calc
    _ ≤ (1-ζ)*(|fairTagClip 1 (v+1-X)-fairTagClip 1 (v+1-Y)|+
        |fairTagClip 1 (v-X)-fairTagClip 1 (v-Y)|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (sub_nonneg.mpr hζ.2)
    _ ≤ (1-ζ)*(|x-y|+|x-y|) := mul_le_mul_of_nonneg_left
      (add_le_add (hStep (v+1)) (hStep v)) (sub_nonneg.mpr hζ.2)
    _ ≤ _ := by nlinarith [mul_nonneg hζ.1 (abs_nonneg (x-y))]

lemma fairGridTag_sum {d : ℕ} (hd : 0<d) (ζ x : ℝ) :
    ∑ j : Fin d,fairGridTag d ζ x j=1 := by
  let X := fairGridPhase d x
  have hD : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
  have hx : 0≤X := fairTagClip_nonneg (by
    have hh : 1≤d := hd
    exact sub_nonneg.mpr (by exact_mod_cast hh)) x
  have hX : X≤(d:ℝ)-1 := fairTagClip_top _ _
  have hFirst : fairTagClip 1 (0-X)=0 := by
    unfold fairTagClip
    rw [max_eq_left (sub_nonpos.mpr hx),min_eq_right zero_le_one]
  have hLast : fairTagClip 1 ((d:ℝ)-X)=1 := by
    unfold fairTagClip
    have hD' : 1≤(d:ℝ)-X := by linarith
    exact min_eq_left (hD'.trans (le_max_right _ _))
  have hTel : (∑ j : Fin d, (fairTagClip 1 ((j:ℝ)+1-X)-
      fairTagClip 1 ((j:ℝ)-X)))=1 := by
    have h : ∀ n : ℕ, (∑ j ∈ Finset.range n,
        (fairTagClip 1 ((j:ℝ)+1-X)-fairTagClip 1 ((j:ℝ)-X))) =
          fairTagClip 1 ((n:ℝ)-X)-fairTagClip 1 (0-X) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ,ih,Nat.cast_succ]
          abel
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>
      fairTagClip 1 ((j:ℝ)+1-X)-fairTagClip 1 ((j:ℝ)-X))]
    rw [h,hLast,hFirst,sub_zero]
  unfold fairGridTag
  change (∑ j : Fin d,(ζ/(d:ℝ)+(1-ζ)*(fairTagClip 1 ((j:ℝ)+1-X)-fairTagClip 1
    ((j:ℝ)-X))))=1
  rw [Finset.sum_add_distrib,←Finset.mul_sum,hTel,mul_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem fairGridTag_peak {d : ℕ} (ζ : ℝ) (j : Fin d) :
    fairGridTag d ζ (j:ℝ) j=1-ζ+ζ/(d:ℝ) := by
  have hc : fairGridPhase d (j:ℝ)=(j:ℝ) := by
    unfold fairGridPhase
    apply fairTagClip_eq (by positivity)
    have hn : (j:ℕ)+1≤d := j.isLt
    have h := (show (j:ℝ)+1≤(d:ℝ) by exact_mod_cast hn)
    linarith
  unfold fairGridTag
  rw [hc,show (j:ℝ)+1-(j:ℝ)=1 by ring,sub_self,
    fairTagClip_eq zero_le_one le_rfl,fairTagClip_eq le_rfl zero_le_one]
  ring

lemma fairLogTagMass_sum {J : Type*} [Fintype J] (r : J→ℝ→ℝ)
    (hSum : ∀ x,∑ j,r j x=1) {t : ℝ} (ht : 0≤t) :
    ∑ j,fairLogTagMass (r j) t=t := by
  rcases eq_or_lt_of_le ht with h|h
  · rw [←h]
    simp [fairLogTagMass]
  · simp only [fairLogTagMass,ite_eq_left h,←Finset.mul_sum,hSum,mul_one]

/-- Exact variation isometry of the monotone tags on each real density. -/
theorem fairLogTagMass_abs_sum {J : Type*} [Fintype J] (r : J→ℝ→ℝ)
    (hSum : ∀ x,∑ j,r j x=1) (hMono : ∀ j,Monotone (fairLogTagMass (r j)))
    {t u : ℝ} (ht : 0≤t) (hu : 0≤u) :
    ∑ j,|fairLogTagMass (r j) t-fairLogTagMass (r j) u|=|t-u| := by
  rcases le_total t u with h|h
  · simp_rw [abs_of_nonpos (sub_nonpos.mpr (hMono _ h)),neg_sub,
      Finset.sum_sub_distrib,fairLogTagMass_sum r hSum ht,fairLogTagMass_sum r hSum hu,
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · simp_rw [abs_of_nonneg (sub_nonneg.mpr (hMono _ h)),Finset.sum_sub_distrib,
      fairLogTagMass_sum r hSum ht,fairLogTagMass_sum r hSum hu,abs_of_nonneg (sub_nonneg.mpr h)]

#print axioms fairGridTag_sum
#print axioms fairGridTag_peak
#print axioms fairLogTagMass_abs_sum
end FairTagProfiles

section FairLowerTagCalibration

def fairTwoTagProfile (ν phase : ℝ) (j : Bool) : ℝ :=
  if j then 1/2+fairTagClip 1 (ν*(-phase))/8 else 1/2-fairTagClip 1 (ν*(-phase))/8

lemma fairTwoTagProfile_floor (ν x : ℝ) (j : Bool) : (3:ℝ)/8≤fairTwoTagProfile ν x j := by
  have h₁ := fairTagClip_nonneg (by norm_num : (0:ℝ)≤1) (ν*(-x))
  have h₂ := fairTagClip_top 1 (ν*(-x))
  unfold fairTwoTagProfile
  split_ifs <;> linarith

lemma fairTwoTagProfile_sum (ν x : ℝ) : ∑ j : Bool,fairTwoTagProfile ν x j=1 := by
  norm_num [fairTwoTagProfile]

lemma fairTwoTagProfile_logSlope {ν : ℝ} (hν : 0≤ν) (x y : ℝ) (j : Bool) :
    |fairTwoTagProfile ν x j-fairTwoTagProfile ν y j|≤(ν/8)*|x-y| := by
  have h := fairTagClip_abs_le 1 (ν*(-x)) (ν*(-y))
  rw [show ν*(-x)-ν*(-y)=ν*(y-x) by ring,abs_mul,abs_of_nonneg hν,abs_sub_comm y x] at h
  unfold fairTwoTagProfile
  split_ifs with hj
  · rw [show (1/2+fairTagClip 1 (ν*(-x))/8)-(1/2+fairTagClip 1 (ν*(-y))/8)=
      (fairTagClip 1 (ν*(-x))-fairTagClip 1 (ν*(-y)))/8 by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤8)]
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by ring)
  · rw [show (1/2-fairTagClip 1 (ν*(-x))/8)-(1/2-fairTagClip 1 (ν*(-y))/8)=
      (fairTagClip 1 (ν*(-y))-fairTagClip 1 (ν*(-x)))/8 by ring,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤8),
      abs_sub_comm]
    exact (div_le_div_of_nonneg_right h (by norm_num)).trans_eq (by ring)

lemma fairTwoTagProfile_unit (ν : ℝ) :
    fairTwoTagProfile ν (Real.log 1) true=1/2 := by
  simp [fairTwoTagProfile,fairTagClip]

lemma fairTwoTagProfile_average {ν : ℝ} (hν : 0≤ν) {n : ℕ} (hn : 0<n) :
    fairTwoTagProfile ν (Real.log ((n:ℝ)⁻¹)) true=1/2+min 1 (ν*Real.log n)/8 := by
  have hn' : (1:ℝ)≤(n:ℝ) := by exact_mod_cast (show 1≤n from hn)
  simp [fairTwoTagProfile,fairTagClip,Real.log_inv,
    max_eq_right (mul_nonneg hν (Real.log_nonneg hn'))]

theorem fairTwoTagMass_monotone {ν : ℝ} (hν : ν∈Icc (0:ℝ) 1) (j : Bool) :
    Monotone (fairLogTagMass (fun x=>fairTwoTagProfile ν x j)) :=
  fairLogTagMass_monotone _ (ν/8) (3/8) (by linarith [hν.1]) (by linarith [hν.2])
    (fun x=>fairTwoTagProfile_floor ν x j) (fun x y=>fairTwoTagProfile_logSlope hν.1 x y j)

def fairPhaseLogProfile (d : ℕ) (ζ : ℝ) (M : ℕ) (x : ℝ) (j : Fin d) : ℝ :=
  fairGridTag d ζ (-x/((M:ℝ)*Real.log 2)) j

lemma fairPhaseLogProfile_slope {d M : ℕ} (hM : 0<M) {ζ : ℝ} (hζ : ζ∈Icc (0:ℝ) 1)
    (x y : ℝ) (j : Fin d) :
    |fairPhaseLogProfile d ζ M x j-fairPhaseLogProfile d ζ M y j|≤
      (2/((M:ℝ)*Real.log 2))*|x-y| := by
  let c := (M:ℝ)*Real.log 2
  have hc : 0<c := mul_pos (by exact_mod_cast hM) (Real.log_pos (by norm_num))
  have h := fairGridTag_abs_le hζ (-x/c) (-y/c) j
  rw [show -x/c- -y/c=(y-x)/c by ring,abs_div,abs_of_nonneg hc.le,abs_sub_comm y x] at h
  exact h.trans_eq (by ring)

theorem fairPhaseLogProfile_peak {d M : ℕ} (hM : 0<M) (ζ : ℝ) (j : Fin d) :
    fairPhaseLogProfile d ζ M (Real.log (((2:ℝ)^(j.val*M))⁻¹)) j =
      1-ζ+ζ/(d:ℝ) := by
  have hc : 0<(M:ℝ)*Real.log 2 := mul_pos (by exact_mod_cast hM) (Real.log_pos (by norm_num))
  unfold fairPhaseLogProfile
  rw [Real.log_inv,neg_neg,Real.log_pow,Nat.cast_mul,mul_assoc,mul_div_cancel_right₀ _ hc.ne']
  exact fairGridTag_peak ζ j

theorem fairPhaseLogProfile_eventualMonotone {d : ℕ} (hd : 0<d) {ζ : ℝ}
    (hζ : ζ∈Ioc (0:ℝ) 1) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℕ,0<M ∧ 2/((M:ℝ)*Real.log 2)≤ε ∧
      ∀ j : Fin d, Monotone (fairLogTagMass (fun x=>fairPhaseLogProfile d ζ M x j)) := by
  let b := min ε (ζ/(d:ℝ))
  have hb : 0<b := lt_min hε (div_pos hζ.1 (by exact_mod_cast hd))
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM⟩ := exists_nat_gt (2/(b*Real.log 2))
  have hM' : 0<(M:ℝ) := (by positivity : 0<2/(b*Real.log 2)).trans hM
  have hc : 0<(M:ℝ)*Real.log 2 := mul_pos hM' hlog
  have hN : 0<M := by exact_mod_cast hM'
  have hB : 2/((M:ℝ)*Real.log 2)≤b := by
    have hB' := (div_lt_iff₀ (mul_pos hb hlog)).mp hM
    exact (div_le_iff₀ hc).mpr (by linarith [show (M:ℝ)*(b*Real.log 2)=b*((M:ℝ)*Real.log 2) by ring])
  refine ⟨M,hN,hB.trans (min_le_left _ _),fun j=>?_⟩
  exact fairLogTagMass_monotone _ _ _
    (by positivity) (hB.trans (min_le_right _ _)) (fun _=>fairGridTag_floor hζ.2 _ j)
    (fun x y=>fairPhaseLogProfile_slope hN ⟨hζ.1.le,hζ.2⟩ x y j)

#print axioms fairTwoTagMass_monotone
#print axioms fairTwoTagProfile_average
#print axioms fairPhaseLogProfile_peak
#print axioms fairPhaseLogProfile_eventualMonotone
end FairLowerTagCalibration

section FairFiniteRankTag
variable {S B Y : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
open scoped ENNReal NNReal BigOperators
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

def fairFiniteRankLogProfile (ν : B→ℝ) (p : S→B) (j : Bool) (x : S) (z : ℝ) : ℝ :=
  fairTwoTagProfile (ν (p x)) z j

lemma fairFiniteRankLogProfile_measurable (hp : Measurable p) {ν : B→ℝ} (hν : Measurable ν)
    (j : Bool) : Measurable (uncurry (fairFiniteRankLogProfile ν p j)) := by
  have hm : Measurable (fun z : S×ℝ=>ν (p z.1)*(-z.2)) :=
    ((hν.comp hp).comp measurable_fst).mul measurable_snd.neg
  have hC : Measurable (fairTagClip 1 ∘ (fun z : S×ℝ=>ν (p z.1)*(-z.2))) :=
    (measurable_const.min (measurable_const.max measurable_id)).comp hm
  cases j
  · exact measurable_const.sub (hC.div_const _)
  · exact measurable_const.add (hC.div_const _)

lemma fairFiniteRankLogProfile_slope {ν : B→ℝ} (hD : ∀ x,ν x∈Icc (0:ℝ) 1)
    (j : Bool) (x : S) (t u : ℝ) :
    |fairFiniteRankLogProfile ν p j x t-fairFiniteRankLogProfile ν p j x u|≤
      (ν (p x)/8)*|t-u| := fairTwoTagProfile_logSlope (hD (p x)).1 t u j

def fairFiniteRankTags (hp : Measurable p) (ν : B→ℝ) (hν : Measurable ν)
    (hD : ∀ x,ν x∈Icc (0:ℝ) 1) : FairPhysicalTags S Bool :=
  FairPhysicalTags.ofLogProfile (fairFiniteRankLogProfile ν p) (fun _=>0)
    (fairFiniteRankLogProfile_measurable hp hν) measurable_const (1/8) (3/8)
    (by norm_num) (by norm_num)
    (fun j x t=>fairTwoTagProfile_floor (ν (p x)) t j)
    (fun j x t u=>(fairFiniteRankLogProfile_slope hD j x t u).trans
      (mul_le_mul_of_nonneg_right (by linarith [(hD (p x)).2]) (abs_nonneg _)))
    (fun x t=>fairTwoTagProfile_sum (ν (p x)) t)
    (fun j:Bool=>if j then 1 else 0) (by simp)

theorem fairFiniteRankTags_gain (hp : Measurable p) (ν : B→ℝ) (hν : Measurable ν)
    (hD : ∀ x,ν x∈Icc (0:ℝ) 1) (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : a.map p=μ) (hb : b.map p=μ) :
    let H := fairFiniteRankTags hp ν hν hD
    fairBinaryRisk a b-fairBinaryRisk (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) ≤
      (∫ x,(ν x)^2 ∂μ)/12 := by
  let H := fairFiniteRankTags hp ν hν hD
  have h := fairCarrierLog_encoder_variable_gain_bound (fairFiniteRankLogProfile ν p) (fun _=>0)
    (fairFiniteRankLogProfile_measurable hp hν) measurable_const (1/8) (3/8)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j x t=>fairTwoTagProfile_floor (ν (p x)) t j)
    (fun x=>ν (p x)/8) ((hν.comp hp).div_const _)
    (fun x=>⟨div_nonneg (hD (p x)).1 (by norm_num),by linarith [(hD (p x)).2]⟩)
    (fairFiniteRankLogProfile_slope hD) (fun x t=>fairTwoTagProfile_sum (ν (p x)) t)
    (fun j:Bool=>if j then 1 else 0) (by simp) κ a b
  have he (x : S) : (Fintype.card Bool:ℝ)*(ν (p x)/8)^2/(3/8)=(ν (p x))^2/12 := by
    simp only [Fintype.card_bool,Nat.cast_ofNat]
    ring
  have ha' : (∫ x,(ν (p x))^2/12 ∂a)=(∫ y,(ν y)^2 ∂μ)/12 := by
    rw [←integral_map hp.aemeasurable ((hν.pow_const _).div_const _).aestronglyMeasurable,
      ha,integral_div]
  have hb' : (∫ x,(ν (p x))^2/12 ∂b)=(∫ y,(ν y)^2 ∂μ)/12 := by
    rw [←integral_map hp.aemeasurable ((hν.pow_const _).div_const _).aestronglyMeasurable,
      hb,integral_div]
  change fairBinaryRisk a b-fairBinaryRisk (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b)≤
    ((∫ x,(Fintype.card Bool:ℝ)*(ν (p x)/8)^2/(3/8) ∂a)+
     (∫ x,(Fintype.card Bool:ℝ)*(ν (p x)/8)^2/(3/8) ∂b))/2 at h
  simp_rw [he,ha',hb'] at h
  exact h.trans_eq (by ring)

#print axioms fairFiniteRankTags_gain
end FairFiniteRankTag

open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments

section CalibratedPhysicalTagRows
variable {S J : Type*} [MeasurableSpace S] [Fintype J] [Nonempty J]
variable [MeasurableSpace J] [MeasurableSingletonClass J]
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false

theorem fairLogTag_calibrated_row_piece (r : J→S→ℝ→ℝ) (c : S→ℝ)
    (H : FairPhysicalTags S J) (hH : H.weight=fairPhysicalLogWeight r c)
    (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    {C : Set S} (hC : MeasurableSet C) (ℓ t : ℝ) (hℓ : 0<ℓ) (ht : 0<t)
    (hκ : κ.restrict C=ENNReal.ofReal ℓ • b) (ha : a.restrict C=ENNReal.ofReal t • b)
    (hc : ∀ x∈C,c x=Real.log ℓ) (j : J) (s : ℝ) (hs : 0≤s)
    (hr : ∀ x∈C,r j x (Real.log t)=s) :
    (fairCarrierTag H κ a j).restrict C=ENNReal.ofReal (t*s) • b := by
  let f := C.indicator (fun _=>ENNReal.ofReal (t/ℓ))
  have hf : Measurable f := measurable_const.indicator hC
  have hRatio : t/ℓ * ℓ=t := div_mul_cancel₀ _ hℓ.ne'
  have hN : 0≤t/ℓ := div_nonneg ht.le hℓ.le
  have hF : κ.withDensity f=a.restrict C := by
    rw [show κ.withDensity f = (κ.restrict C).withDensity (fun _=>ENNReal.ofReal (t/ℓ)) from
      withDensity_indicator hC _,withDensity_const,hκ,smul_smul,←ENNReal.ofReal_mul hN,hRatio,ha]
  have hAC : (a.restrict C)≪κ := hF ▸ withDensity_absolutelyContinuous _ _
  have hRN := Measure.rnDeriv_withDensity κ hf
  rw [hF] at hRN
  rw [←fairCarrierTag_restrict H κ a j hC,fairCarrierTag,
    Measure.singularPart_eq_zero_of_ac hAC,smul_zero,add_zero]
  have hV : κ.withDensity (fairCarrierDensity H κ (a.restrict C) j) =
      κ.withDensity (C.indicator (fun _=>ENNReal.ofReal (t/ℓ*s))) := by
    apply withDensity_congr_ae
    filter_upwards [hRN] with x hx
    unfold fairCarrierDensity
    rw [hx]
    by_cases h : x∈C
    · simp only [f,Set.indicator_of_mem h,hH]
      rw [fairPhysicalLogWeight_ofReal _ _ _ _ hN,hc x h,Real.log_div ht.ne' hℓ.ne']
      have hL : Real.log ℓ+(Real.log t-Real.log ℓ)=Real.log t := by ring
      rw [hL,hr x h]
    · rw [show f x=0 by simp [f,Set.indicator_of_notMem h],H.weight_zero,Set.indicator_of_notMem h]
  rw [hV,withDensity_indicator hC,withDensity_const,hκ,smul_smul,←ENNReal.ofReal_mul (mul_nonneg hN hs)]
  congr 2
  field_simp

theorem fairTaggedLaw_readout_event (ρ : J→Measure S) (j : J) {C : Set S} (hC : MeasurableSet C) :
    fairTaggedLaw ρ (fairTagSlab j ∩ Prod.snd ⁻¹' C)=ρ j C := by
  have hm : MeasurableSet (Prod.snd ⁻¹' C : Set (J×S)) := measurable_snd hC
  rw [inter_comm,←Measure.restrict_apply hm,fairTaggedLaw_slab,
    Measure.map_apply (fairTagInsert_measurable j) hm]
  rfl

#print axioms fairLogTag_calibrated_row_piece
#print axioms fairTaggedLaw_readout_event
end CalibratedPhysicalTagRows


section VariableCalibratedRows
variable {S J : Type*} [MeasurableSpace S] [Fintype J] [Nonempty J]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
open scoped ENNReal NNReal BigOperators

theorem fairLogTag_calibrated_density_piece (r : J→S→ℝ→ℝ) (c : S→ℝ)
    (H : FairPhysicalTags S J) (hH : H.weight=fairPhysicalLogWeight r c)
    (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    {C : Set S} (hC : MeasurableSet C) (hb : b Cᶜ=0) (ℓ t : ℝ) (hℓ : 0<ℓ) (ht : 0<t)
    (hκ : κ.restrict C=ENNReal.ofReal ℓ • b) (ha : a.restrict C=ENNReal.ofReal t • b)
    (hc : ∀ x∈C,c x=Real.log ℓ) (j : J) (s : S→ℝ) (hs : Measurable s) (h₀ : ∀ x,0≤s x)
    (hr : ∀ x∈C,r j x (Real.log t)=s x) :
    (fairCarrierTag H κ a j).restrict C=b.withDensity (fun x=>ENNReal.ofReal (t*s x)) := by
  let f := C.indicator (fun _=>ENNReal.ofReal (t/ℓ))
  have hf : Measurable f := measurable_const.indicator hC
  have hRatio : t/ℓ * ℓ=t := div_mul_cancel₀ _ hℓ.ne'
  have hN : 0≤t/ℓ := div_nonneg ht.le hℓ.le
  have hF : κ.withDensity f=a.restrict C := by
    rw [show κ.withDensity f = (κ.restrict C).withDensity (fun _=>ENNReal.ofReal (t/ℓ)) from
      withDensity_indicator hC _,withDensity_const,hκ,smul_smul,←ENNReal.ofReal_mul hN,hRatio,ha]
  have hAC : (a.restrict C)≪κ := hF ▸ withDensity_absolutelyContinuous _ _
  have hRN := Measure.rnDeriv_withDensity κ hf
  rw [hF] at hRN
  rw [←fairCarrierTag_restrict H κ a j hC,fairCarrierTag,
    Measure.singularPart_eq_zero_of_ac hAC,smul_zero,add_zero]
  have hV : κ.withDensity (fairCarrierDensity H κ (a.restrict C) j) =
      κ.withDensity (C.indicator (fun x=>ENNReal.ofReal (t/ℓ*s x))) := by
    apply withDensity_congr_ae
    filter_upwards [hRN] with x hx
    unfold fairCarrierDensity
    rw [hx]
    by_cases h : x∈C
    · simp only [f,Set.indicator_of_mem h,hH]
      rw [fairPhysicalLogWeight_ofReal _ _ _ _ hN,hc x h,Real.log_div ht.ne' hℓ.ne']
      have hL : Real.log ℓ+(Real.log t-Real.log ℓ)=Real.log t := by ring
      rw [hL,hr x h]
    · rw [show f x=0 by simp [f,Set.indicator_of_notMem h],H.weight_zero,Set.indicator_of_notMem h]
  rw [hV,withDensity_indicator hC,hκ,withDensity_smul_measure,←withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  change ENNReal.ofReal ℓ * ENNReal.ofReal (t/ℓ*s x) = _
  rw [←ENNReal.ofReal_mul hℓ.le]
  congr 1
  field_simp

#print axioms fairLogTag_calibrated_density_piece
end VariableCalibratedRows


section PhysicalFiniteSheetReadout
variable {S B J I : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype I]
open scoped ENNReal NNReal BigOperators
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

theorem sameFiniteSheetCoverage (a b : Measure S) [IsFiniteMeasure a] (hab : b≤a)
    {C : I→Set S} (hC : ∀ i,MeasurableSet (C i)) (hD : Pairwise (Disjoint on C))
    {U : Set S} (hU : MeasurableSet U) (hSub : ∀ i,C i⊆U)
    (hFull : a U=∑ i,a (C i)) :
    b U=∑ i,b (C i) := by
  let V := ⋃ i,C i
  have hV : MeasurableSet V := MeasurableSet.iUnion hC
  have hVS : V⊆U := iUnion_subset hSub
  have ha : a V=a U := by simpa only [V,measure_iUnion hD hC,tsum_fintype] using hFull.symm
  have hZero : a (U\V)=0 := by
    have hh := measure_sdiff (μ:=a) hVS hV.nullMeasurableSet (measure_ne_top a V)
    rw [ha,tsub_self] at hh
    exact hh
  have hab' : b (U\V)=0 := measure_mono_null (subset_refl _) ((nonpos_iff_eq_zero).mp ((hab _).trans_eq hZero))
  have he : U=V∪(U\V) := by rw [union_sdiff_self,union_eq_self_of_subset_left hVS]
  have hd : Disjoint V (U\V) := disjoint_sdiff_right
  rw [he,measure_union hd (hU.diff hV),hab',add_zero]
  exact (measure_iUnion hD hC).trans (tsum_fintype _)

lemma fairPhysicalCarrierTag_zero (H : FairPhysicalTags S J) (κ : Measure S) [IsFiniteMeasure κ] (j : J) :
    fairCarrierTag H κ (0 : Measure S) j=0 := le_bot_iff.mp (show fairCarrierTag H κ (0 : Measure S) j≤⊥ from fairCarrierTag_le H κ 0 j)

 /-- Exact finite sheet evaluation with actual full-space marginals.
Several sheets may share a base event; the disjointness is physical. -/
theorem fairLogTag_finiteSheet_readout
    (p : S→B) (hp : Measurable p) (μ : Measure B) [IsFiniteMeasure μ]
    (U : Set B) (hU : MeasurableSet U) (X : I→Set B)
    (C : I→Set S) (hC : ∀ i,MeasurableSet (C i))
    (hDisj : Pairwise (Disjoint on C)) (hSub : ∀ i,C i⊆p ⁻¹' U)
    (γ : I→Measure S) [∀ i,IsFiniteMeasure (γ i)]
    (hγ : ∀ i,γ i (C i)ᶜ=0) (hMarg : ∀ i,(γ i).map p=μ.restrict (X i))
    (r : J→S→ℝ→ℝ) (c : S→ℝ)
    (H : FairPhysicalTags S J) (hH : H.weight=fairPhysicalLogWeight r c)
    (κ a : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] (ha : a.map p=μ)
    (ℓ t : I→ℝ) (hℓ : ∀ i,0<ℓ i) (ht : ∀ i,t i∈Icc (0:ℝ) 1)
    (hκ : ∀ i,κ.restrict (C i)=ENNReal.ofReal (ℓ i) • γ i)
    (hA : ∀ i,a.restrict (C i)=ENNReal.ofReal (t i) • γ i)
    (hc : ∀ i x,x∈C i→c x=Real.log (ℓ i))
    (hFull : μ U=∑ i,ENNReal.ofReal (t i)*μ (X i))
    (s : I→B→ℝ) (hs : ∀ i,Measurable (s i)) (hS : ∀ i x,s i x∈Icc (0:ℝ) 1)
    (j : J) (hr : ∀ (i : I) (x : S), x ∈ C i → (r j) x (Real.log (t i))=s i (p x)) :
    (fairCarrierEncoder H κ a (fairTagSlab j ∩ (p ∘ Prod.snd) ⁻¹' U)).toReal =
      ∑ i, ∫ x in X i,t i*s i x ∂μ := by
  have hγM (i : I) : γ i univ=μ (X i) := by
    have h := congrArg (fun v : Measure B=>v univ) (hMarg i)
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using h
  have hAS (i : I) : a (C i)=ENNReal.ofReal (t i)*μ (X i) := by
    have h := congrArg (fun v : Measure S=>v univ) (hA i)
    simpa only [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,hγM] using h
  have hAC : a (p ⁻¹' U)=∑ i,a (C i) := by
    simp_rw [hAS]
    rwa [←Measure.map_apply hp hU,ha]
  have hOne (i : I) : ((fairCarrierTag H κ a j).restrict (C i))=
      (γ i).withDensity (fun x=>ENNReal.ofReal (t i*s i (p x))) := by
    rcases eq_or_lt_of_le (ht i).1 with h|h
    · have h0 : a.restrict (C i)=0 := by simp [hA i,←h]
      rw [←fairCarrierTag_restrict H κ a j (hC i),h0,fairPhysicalCarrierTag_zero]
      simp [←h]
    · exact fairLogTag_calibrated_density_piece r c H hH κ a (γ i) (hC i) (hγ i) (ℓ i) (t i)
        (hℓ i) h (hκ i) (hA i) (hc i) j (s i ∘ p) ((hs i).comp hp) (fun x=>(hS i (p x)).1)
        (hr i)
  have hMass (i : I) : (fairCarrierTag H κ a j (C i)).toReal=∫ x in X i,t i*s i x ∂μ := by
    rw [←Measure.restrict_apply_univ,hOne]
    have hM : Measurable (fun x : S=>t i*s i (p x)) := measurable_const.mul ((hs i).comp hp)
    rw [threshold_real_weight_mass _ hM
      (fun x=>⟨mul_nonneg (ht i).1 (hS i (p x)).1,
        (mul_le_of_le_one_right (ht i).1 (hS i (p x)).2).trans (ht i).2⟩)]
    have hM' : Measurable (fun x : B=>t i*s i x) := measurable_const.mul (hs i)
    rw [←integral_map hp.aemeasurable hM'.aestronglyMeasurable,hMarg]
  change (fairTaggedLaw (fairCarrierTag H κ a) (fairTagSlab j ∩ Prod.snd ⁻¹' (p ⁻¹' U))).toReal=_
  rw [fairTaggedLaw_readout_event _ j (hp hU),
    sameFiniteSheetCoverage a _ (fairCarrierTag_le H κ a j) hC hDisj (hp hU) hSub hAC,
    ENNReal.toReal_sum (fun i _=>measure_ne_top _ _)]
  exact Finset.sum_congr rfl (fun i _=>hMass i)

#print axioms fairLogTag_finiteSheet_readout
end PhysicalFiniteSheetReadout

set_option maxHeartbeats 500000

/-- Select the bad common phase via the infinite pigeonhole principle.
A subsequence limit of the competitor profiles is not required. -/
theorem fairPhaseInfiniteWitness {J : Type*} [Fintype J] [Nonempty J]
    (v : ℕ→J→ℝ) (hv : ∀ i,∑ j,v i j≤1) (n : J→ℕ) :
    ∃ (j : J) (A : Finset ℕ), A.card=n j ∧
      ∀ i∈A,v i j≤1/(Fintype.card J:ℝ) := by
  classical
  have hCard : (0:ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  have he (i : ℕ) : ∃ j,v i j≤1/(Fintype.card J:ℝ) := by
    by_contra! h
    have hSum := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ)
      (f:=fun _ : J=>1/(Fintype.card J:ℝ)) (g:=v i)
      Finset.univ_nonempty (fun j _=>h j)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div_cancel hCard.ne'] at hSum
    exact (not_lt_of_ge (hv i)) hSum
  let f := fun i=>Classical.choose (he i)
  obtain ⟨j,hJ⟩ := Finite.exists_infinite_fiber f
  let V := f ⁻¹' {j}
  let e : ℕ↪V := Infinite.natEmbedding V
  let π : V↪ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let A := (Finset.range (n j)).map (e.trans π)
  refine ⟨j,A,by simp [A],?_⟩
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  have h : f (e a).val=j := (e a).property
  exact h ▸ Classical.choose_spec (he (e a).val)

def fairUniformMixture {S : Type*} [MeasurableSpace S] (ρ : ℕ→Measure S) (A : Finset ℕ) : Measure S :=
  ((A.card:ℝ≥0)⁻¹) • ∑ i∈A,ρ i

instance fairUniformMixture_finite {S : Type*} [MeasurableSpace S] (ρ : ℕ→Measure S)
    [∀ i,IsFiniteMeasure (ρ i)] (A : Finset ℕ) : IsFiniteMeasure (fairUniformMixture ρ A) := by
  unfold fairUniformMixture
  infer_instance

theorem fairUniformMixture_event {S : Type*} [MeasurableSpace S] (ρ : ℕ→Measure S)
    [∀ i,IsFiniteMeasure (ρ i)] (A : Finset ℕ) {W : Set S} (hW : MeasurableSet W) :
    (fairUniformMixture ρ A W).toReal=(∑ i∈A,(ρ i W).toReal)/(A.card:ℝ) := by
  unfold fairUniformMixture
  rw [Measure.smul_apply]
  change ((((A.card:ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)*((∑ i∈A,ρ i) W)).toReal=_
  rw [ENNReal.toReal_mul,Measure.finsetSum_apply _ _ W,ENNReal.toReal_sum]
  · simp only [ENNReal.coe_toReal,NNReal.coe_inv,NNReal.coe_natCast,div_eq_mul_inv,mul_comm]
  · exact fun i _=>measure_ne_top _ _

lemma fairOverlap_lower_event {S : Type*} [MeasurableSpace S] (a b : Measure S)
    [IsFiniteMeasure a] [IsFiniteMeasure b] {W : Set S} (hW : MeasurableSet W) :
    (a W).toReal-(b W).toReal≤overlapDistance a b := by
  have hm : (a-b) W+(a⊓b) W=a W := by
    simpa only [Measure.add_apply] using congrArg (fun r : Measure S=>r W) (measure_sub_add_meet a b)
  have hm' := congrArg ENNReal.toReal hm
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by
    exact ne_top_of_le_ne_top (measure_ne_top a W) ((inf_le_left : a⊓b≤a) W))] at hm'
  have h := ENNReal.toReal_mono (measure_ne_top b W) ((inf_le_right : a⊓b≤b) W)
  have h' := ENNReal.toReal_mono (measure_ne_top (a-b) univ) (measure_mono (s:=W) (subset_univ _))
  rw [overlapDistance_eq_sub_mass]
  linarith

/-- The exact lower test is simultaneous against every affine competitor:
only the unconditioned finite-mixture identity for its actual laws is read. -/
theorem fairPhysicalPhase_lower_affine {S Ω J : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [Fintype J] [Nonempty J] (r : ℕ→Measure S) (T C : Measure S→Measure Ω)
    (W : J→Set Ω) (hW : ∀ j,MeasurableSet (W j)) (n : J→ℕ) (hN : ∀ j,0<n j)
    (hDisj : Pairwise (Disjoint on W)) (b : ℝ)
    (hFiniteT : ∀ A,IsFiniteMeasure (T (fairUniformMixture r A)))
    (hFiniteC : ∀ A,IsFiniteMeasure (C (fairUniformMixture r A)))
    (hFiniteR : ∀ i,IsFiniteMeasure (C (r i)))
    (hMassC : ∀ i,C (r i) univ≤1)
    (hAffine : ∀ A : Finset ℕ, A.Nonempty →
      C (fairUniformMixture r A)=fairUniformMixture (C ∘ r) A)
    (hPeak : ∀ j A, A.card=n j → b≤(T (fairUniformMixture r A) (W j)).toReal) :
    ∃ A : Finset ℕ, A.Nonempty ∧
      b-1/(Fintype.card J:ℝ)≤overlapDistance (T (fairUniformMixture r A)) (C (fairUniformMixture r A)) := by
  let v := fun i j=>(C (r i) (W j)).toReal
  have hv (i : ℕ) : ∑ j,v i j≤1 := by
    letI := hFiniteR i
    have he : ∑ j,C (r i) (W j) = C (r i) (⋃ j,W j) := by rw [measure_iUnion hDisj hW,tsum_fintype]
    have hf : ∑ j,v i j=(C (r i) (⋃ j,W j)).toReal := by
      rw [←he,ENNReal.toReal_sum (fun j _=>measure_ne_top _ _)]
    rw [hf]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans (hMassC i))).trans_eq ENNReal.toReal_one
  obtain ⟨j,A,hA,hValues⟩ := fairPhaseInfiniteWitness v hv n
  have H : A.Nonempty := Finset.card_pos.mp (hA.symm ▸ hN j)
  refine ⟨A,H,?_⟩
  letI : IsFiniteMeasure (T (fairUniformMixture r A)) := hFiniteT A
  letI : IsFiniteMeasure (C (fairUniformMixture r A)) := hFiniteC A
  letI (i : ℕ) : IsFiniteMeasure ((C ∘ r) i) := hFiniteR i
  have hC : (C (fairUniformMixture r A) (W j)).toReal≤1/(Fintype.card J:ℝ) := by
    rw [hAffine A H,fairUniformMixture_event _ _ (hW j)]
    have hCard : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr H
    apply (div_le_iff₀ hCard).mpr
    calc
      _ ≤ ∑ i∈A,1/(Fintype.card J:ℝ) := Finset.sum_le_sum (fun i hi=>hValues i hi)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact (sub_le_sub (hPeak j A hA) hC).trans
    (fairOverlap_lower_event _ _ (hW j))

#print axioms fairPhaseInfiniteWitness
#print axioms fairPhysicalPhase_lower_affine

section CalibratedCountableRows
variable {S B Y : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
open scoped ENNReal NNReal BigOperators
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000

def fairRowScale (i : ℕ) : ℝ := (2⁻¹:ℝ)^i

lemma fairRowScale_pos (i : ℕ) : 0<fairRowScale i := by unfold fairRowScale; positivity

def fairRowsCarrier (u : ℕ→Measure S) : Measure S :=
  Measure.sum (fun i=>ENNReal.ofReal (fairRowScale i) • u i)

theorem fairRowsCarrier_finite (u : ℕ→Measure S) (M : ℝ≥0∞) (hM : M≠∞)
    (h : ∀ i,u i univ≤M) : IsFiniteMeasure (fairRowsCarrier u) := by
  have hScale (i : ℕ) : ENNReal.ofReal (fairRowScale i)=(2⁻¹:ℝ≥0∞)^i := by
    simp [fairRowScale,ENNReal.ofReal_pow,ENNReal.inv_pow]
  refine ⟨?_⟩
  rw [fairRowsCarrier,Measure.sum_apply _ MeasurableSet.univ]
  calc
    _ ≤ ∑' i,(2⁻¹:ℝ≥0∞)^i*M := ENNReal.tsum_le_tsum fun i=>by
      rw [Measure.smul_apply,smul_eq_mul,hScale]
      exact mul_le_mul' le_rfl (h i)
    _ = 2*M := by rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
    _ < _ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top hM.lt_top

theorem fairRowsCarrier_cut (u : ℕ→Measure S) (C : ℕ→Set S) (hC : ∀ i,MeasurableSet (C i))
    (hD : Pairwise (Disjoint on C)) (hU : ∀ i,u i (C i)ᶜ=0) (i : ℕ) :
    (fairRowsCarrier u).restrict (C i)=ENNReal.ofReal (fairRowScale i) • u i := by
  classical
  unfold fairRowsCarrier
  rw [Measure.restrict_sum _ (hC i)]
  have hSelf : (u i).restrict (C i)=u i := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hU i))
  ext A hA
  rw [Measure.sum_apply _ hA,tsum_eq_single i]
  · rw [Measure.restrict_smul,hSelf]
  · intro j hj
    have hZ : u j (C i)=0 := measure_mono_null
      (Set.disjoint_left.mp (hD hj.symm)) (hU j)
    rw [Measure.restrict_smul,Measure.restrict_eq_zero.mpr hZ,smul_zero]
    rfl

theorem fairRowsComplementFill (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    {U : Set B} (hU : MeasurableSet U) (y₀ : Y) (u : ℕ→Measure S)
    (C : ℕ→Set S) (hC : ∀ i,MeasurableSet (C i)) (hSub : ∀ i,C i⊆p ⁻¹' U)
    (hD : Pairwise (Disjoint on C)) (hU' : ∀ i,SupportedBaseRow P p μ U (C i) (u i)) :
    ∃ r : ℕ→Measure S, (∀ i,(r i).map p=μ) ∧ (∀ i,CountablyGeneratedAC P (r i)) ∧
      (∀ i j,(r i).restrict (C j)=if i=j then u j else 0) := by
  classical
  let w := (P y₀).restrict (p ⁻¹' Uᶜ)
  let r := fun i=>u i+w
  have hMap : w.map p=μ.restrict Uᶜ := by rw [←Measure.restrict_map hp hU.compl,hP]
  have hZ (j : ℕ) : w.restrict (C j)=0 := by
    change ((P y₀).restrict (p ⁻¹' Uᶜ)).restrict (C j)=0
    rw [Measure.restrict_restrict (hC j)]
    have hd : Disjoint (C j) (p ⁻¹' Uᶜ) := Set.disjoint_left.mpr (fun x hx hx'=>hx' (hSub j hx))
    rw [hd.inter_eq,Measure.restrict_empty]
  refine ⟨r,fun i=>?_,fun i=>(hU' i).1.1.add
    ((CountablyGeneratedAC.generator P y₀).mono Measure.restrict_le_self),?_⟩
  · change (u i+w).map p=μ
    rw [Measure.map_add _ _ hp,(hU' i).1.2,hMap,Measure.restrict_add_restrict_compl hU]
  · intro i j
    change (u i+w).restrict (C j)=_
    rw [Measure.restrict_add,hZ,add_zero]
    by_cases h : i=j
    · subst j
      rw [if_pos rfl]
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hU' i).2)
    · rw [if_neg h]
      exact Measure.restrict_eq_zero.mpr (measure_mono_null (Set.disjoint_left.mp (hD (Ne.symm h))) (hU' i).2)

theorem fairUniformMixture_map (hp : Measurable p) (r : ℕ→Measure S) [∀ i,IsFiniteMeasure (r i)]
    (hP : ∀ i,(r i).map p=μ) (A : Finset ℕ) (hA : A.Nonempty) :
    (fairUniformMixture r A).map p=μ := by
  ext W hW
  rw [Measure.map_apply hp hW]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [fairUniformMixture_event r A (hp hW)]
  have hh (i : ℕ) : r i (p ⁻¹' W)=μ W := by rw [←Measure.map_apply hp hW,hP]
  simp_rw [hh]
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀]
  exact_mod_cast (Finset.card_pos.mpr hA).ne'

theorem fairUniformMixture_cut (r u : ℕ→Measure S) (C : ℕ→Set S) (hC : ∀ i,MeasurableSet (C i))
    (h : ∀ i j,(r i).restrict (C j)=if i=j then u j else 0)
    (A : Finset ℕ) {j : ℕ} (hj : j∈A) :
    (fairUniformMixture r A).restrict (C j)=ENNReal.ofReal (1/(A.card:ℝ)) • u j := by
  classical
  have hR : (∑ i∈A,r i).restrict (C j)=u j := by
    ext W hW
    rw [Measure.restrict_apply hW,Measure.finsetSum_apply _ _ (W∩C j)]
    calc
      _ = ∑ i∈A,(r i).restrict (C j) W := Finset.sum_congr rfl (fun i _=> (Measure.restrict_apply hW).symm)
      _ = _ := by
        simp_rw [h]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij]
        · exact fun hd=>False.elim (hd hj)
  unfold fairUniformMixture
  rw [Measure.restrict_smul,hR]
  change ((↑((A.card:ℝ≥0)⁻¹) : ℝ≥0∞) • u j) = _
  congr 1
  have hA : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr (show A.Nonempty from ⟨j,hj⟩)
  rw [one_div,ENNReal.ofReal_inv_of_pos hA]
  rw [ENNReal.coe_inv (by exact_mod_cast hA.ne')]
  norm_cast

theorem fairRowsLogScale_measurable (C : ℕ→Set S) (hC : ∀ i,MeasurableSet (C i))
    (hD : Pairwise (Disjoint on C)) :
    ∃ c : S→ℝ, Measurable c ∧ ∀ i x,x∈C i→c x=Real.log (fairRowScale i) := by
  obtain ⟨j,hj,hj'⟩ := measurable_first_nat (E:=fun x i=>x∈C i) hC
  refine ⟨fun x=>Real.log (fairRowScale (j x)),(measurable_of_countable (fun i : ℕ=>Real.log (fairRowScale i))).comp hj,?_⟩
  intro i x hi
  have hx : j x=i := by
    by_contra h
    exact Set.disjoint_left.mp (hD h) (hj' x ⟨i,hi⟩) hi
  exact congrArg (fun k=>Real.log (fairRowScale k)) hx

#print axioms fairRowsComplementFill
#print axioms fairRowsCarrier_cut
#print axioms fairUniformMixture_cut
end CalibratedCountableRows


section FairFiniteHeadMenu
variable {S B Y : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
open scoped ENNReal NNReal BigOperators
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairCountModulo (m k j : ℕ) (hj : j<m) :
    (∑ n : Fin (k*m), (if n.val % m=j then (1:ℝ≥0∞) else 0))=(k:ℝ≥0∞) := by
  classical
  rw [←Equiv.sum_comp finProdFinEquiv
    (fun n : Fin (k*m)=> if n.val % m=j then (1:ℝ≥0∞) else 0),Fintype.sum_prod_type]
  have hF (u : Fin k) (v : Fin m) : (finProdFinEquiv (u,v)).val % m=v.val := by
    change (v.val+m*u.val)%m=_
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v.isLt]
  simp_rw [hF]
  have hS : (∑ v : Fin m,(if v.val=j then (1:ℝ≥0∞) else 0))=1 := by
    let d : Fin m := ⟨j,hj⟩
    rw [Finset.sum_eq_single d]
    · simp [d]
    · intro b _ hb
      have h : b.val≠j := fun h=>hb (Fin.ext h)
      simp [h]
    · simp
  simp_rw [hS]
  simp

/-- Full nominal states produced by simultaneously filling any one row
of each of finitely many rank strata, and an unchanged complement. -/
theorem fairFiniteHead_realize (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    {M : ℕ} (X : Fin M→Set B) (hX : ∀ m,MeasurableSet (X m))
    (hXd : Pairwise (Disjoint on X)) (y₀ : Y)
    (C : (m : Fin M)→Fin (m.val+2)→Set S)
    (γ : (m : Fin M)→Fin (m.val+2)→Measure S)
    (hC : ∀ m j,MeasurableSet (C m j)) (hSub : ∀ m j,C m j⊆p ⁻¹' X m)
    (hDisj : ∀ m,Pairwise (Disjoint on C m))
    (hR : ∀ m j,SupportedBaseRow P p μ (X m) (C m j) (γ m j)) :
    ∃ r : ℕ→Measure S, (∀ n,(r n).map p=μ) ∧ (∀ n,CountablyGeneratedAC P (r n)) ∧
      ∀ n m j,(r n).restrict (C m j)=if n%(m.val+2)=j.val then γ m j else 0 := by
  classical
  let U := ⋃ m,X m
  have hU : MeasurableSet U := MeasurableSet.iUnion hX
  let base := (P y₀).restrict (p ⁻¹' Uᶜ)
  let color := fun n (m : Fin M)=>(⟨n%(m.val+2),Nat.mod_lt _ (by omega)⟩:Fin (m.val+2))
  let row := fun n m=>γ m (color n m)
  let r := fun n=>Measure.sum (row n)+base
  have hmapBase : base.map p=μ.restrict Uᶜ := by rw [←Measure.restrict_map hp hU.compl,hP]
  have hmap (n : ℕ) : (Measure.sum (row n)).map p=μ.restrict U := by
    rw [Measure.map_sum hp.aemeasurable]
    ext A hA
    rw [Measure.sum_apply _ hA,Measure.restrict_apply hA,inter_iUnion,
      measure_iUnion (fun i j hij=>(hXd hij).mono inter_subset_right inter_subset_right)
        (fun i=>hA.inter (hX i))]
    congr 1
    funext m
    rw [show (row n m).map p=μ.restrict (X m) from (hR m (color n m)).1.2,
      Measure.restrict_apply hA]
  refine ⟨r,fun n=>?_,fun n=>?_,?_⟩
  · change (Measure.sum (row n)+base).map p=μ
    rw [Measure.map_add _ _ hp,hmap,hmapBase,Measure.restrict_add_restrict_compl hU]
  · exact (CountablyGeneratedAC.sum (fun m=>(hR m (color n m)).1.1)).add
      ((CountablyGeneratedAC.generator P y₀).mono Measure.restrict_le_self)
  · intro n m j
    have hZeroBase : base.restrict (C m j)=0 := by
      change ((P y₀).restrict (p ⁻¹' Uᶜ)).restrict (C m j)=0
      rw [Measure.restrict_restrict (hC m j)]
      have hd : Disjoint (C m j) (p ⁻¹' Uᶜ) := Set.disjoint_left.mpr
        (fun x hx hx'=>hx' (mem_iUnion.mpr ⟨m,hSub m j hx⟩))
      rw [hd.inter_eq,Measure.restrict_empty]
    change (Measure.sum (row n)+base).restrict (C m j)=_
    rw [Measure.restrict_add,hZeroBase,add_zero,Measure.restrict_sum _ (hC m j)]
    have hOff (l : Fin M) (h : l≠m) : (row n l).restrict (C m j)=0 := by
      have hDJ : Disjoint (C m j) (C l (color n l)) := Set.disjoint_left.mpr
        (fun x hx hy=>(Set.disjoint_left.mp (hXd (Ne.symm h))) (hSub m j hx) (hSub l (color n l) hy))
      exact Measure.restrict_eq_zero.mpr (measure_mono_null (Set.disjoint_left.mp hDJ) (hR l _).2)
    ext A hA
    rw [Measure.sum_apply _ hA,tsum_eq_single m]
    · by_cases h : n%(m.val+2)=j.val
      · have he : color n m=j := Fin.ext h
        rw [if_pos h]
        change (γ m (color n m)).restrict (C m j) A=_
        rw [he,Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hR m j).2)]
      · rw [if_neg h]
        have hd : Disjoint (C m j) (C m (color n m)) :=
          hDisj m (fun hh=>h (congrArg Fin.val hh).symm)
        rw [Measure.restrict_eq_zero.mpr (measure_mono_null (Set.disjoint_left.mp hd) (hR m _).2)]
    · intro l hl
      rw [hOff l hl]
      rfl

theorem fairFiniteHead_mean_cut (N m j : ℕ) (hm : m∣N) (hj : j<m) (hN : 0<N)
    (r : ℕ→Measure S) (u : Measure S) {C : Set S} (hC : MeasurableSet C)
    (h : ∀ n,(r n).restrict C=if n%m=j then u else 0) :
    (fairUniformMixture r (Finset.range N)).restrict C=ENNReal.ofReal (1/(m:ℝ)) • u := by
  classical
  obtain ⟨k,hk⟩ := hm
  have hMk : 0<m*k := by rwa [←hk]
  have hK : 0<k := Nat.pos_of_ne_zero (fun h=>by simp [h] at hMk)
  have hm' : 0<m := Nat.zero_lt_of_lt hj
  have hNK : N=k*m := hk.trans (Nat.mul_comm m k)
  have hSum : (∑ n∈Finset.range N,r n).restrict C = (k:ℝ≥0∞) • u := by
    ext W hW
    rw [Measure.restrict_apply hW,Measure.finsetSum_apply _ _ (W∩C),Measure.smul_apply,smul_eq_mul]
    simp_rw [←Measure.restrict_apply hW,h]
    rw [hNK,←Fin.sum_univ_eq_sum_range]
    have hMul (n : Fin (k*m)) :
        (if n.val % m=j then u else 0) W=(if n.val % m=j then (1:ℝ≥0∞) else 0)*u W := by
      split_ifs <;> simp
    simp_rw [hMul,←Finset.sum_mul,fairCountModulo m k j hj]
  unfold fairUniformMixture
  rw [Measure.restrict_smul,hSum,Finset.card_range]
  change (↑((N:ℝ≥0)⁻¹) : ℝ≥0∞) • (k:ℝ≥0∞) • u = _
  rw [smul_smul,ENNReal.coe_inv (by exact_mod_cast hN.ne')]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' _ ENNReal.ofReal_ne_top).mp
  · rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.coe_toReal,NNReal.coe_natCast,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity),hNK,Nat.cast_mul]
    field_simp
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast hN.ne')) (ENNReal.natCast_ne_top _)

#print axioms fairFiniteHead_realize
#print axioms fairFiniteHead_mean_cut
end FairFiniteHeadMenu


section FairFiniteMenuJensen
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairProbabilityOverlap_comm (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hm : a univ=b univ) : overlapDistance a b=overlapDistance b a := by
  unfold overlapDistance
  rw [hm,inf_comm]

/-- One finite calibrated menu separates an encoder from every affine
comparison by half its true barycentric event discrepancy. -/
theorem fairFiniteMenu_eventGap (ρ : ℕ→Measure S) (F : Finset ℕ) (hF : F.Nonempty)
    (T A : Measure S→Measure Ω) (W : Set Ω) (hW : MeasurableSet W)
    [∀ i,IsProbabilityMeasure (T (ρ i))] [∀ i,IsProbabilityMeasure (A (ρ i))]
    [IsProbabilityMeasure (T (fairUniformMixture ρ F))]
    [IsProbabilityMeasure (A (fairUniformMixture ρ F))]
    (hA : A (fairUniformMixture ρ F)=fairUniformMixture (A ∘ ρ) F)
    (s k : ℝ) (hMean : (T (fairUniformMixture ρ F) W).toReal=s+k)
    (hEach : ∀ i∈F,(T (ρ i) W).toReal=s) :
    (k/2≤overlapDistance (T (fairUniformMixture ρ F)) (A (fairUniformMixture ρ F))) ∨
      ∃ i∈F,k/2≤overlapDistance (T (ρ i)) (A (ρ i)) := by
  by_contra! h
  have hCard : (0:ℝ)<F.card := by exact_mod_cast Finset.card_pos.mpr hF
  have hVertex (i : ℕ) (hi : i∈F) : (A (ρ i) W).toReal≤s+k/2 := by
    have hv := fairOverlap_lower_event (A (ρ i)) (T (ρ i)) hW
    rw [fairProbabilityOverlap_comm _ _ (by rw [measure_univ,measure_univ]),hEach i hi] at hv
    linarith [h.2 i hi]
  have hAvg : (A (fairUniformMixture ρ F) W).toReal≤s+k/2 := by
    letI (i : ℕ) : IsFiniteMeasure ((A ∘ ρ) i) := inferInstanceAs (IsFiniteMeasure (A (ρ i)))
    rw [hA,fairUniformMixture_event _ _ hW]
    apply (div_le_iff₀ hCard).mpr
    calc
      _ ≤ ∑ i∈F,(s+k/2) := Finset.sum_le_sum (fun i hi=>hVertex i hi)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have hM := fairOverlap_lower_event (T (fairUniformMixture ρ F)) (A (fairUniformMixture ρ F)) hW
  linarith [h.1]

#print axioms fairFiniteMenu_eventGap
end FairFiniteMenuJensen


section FairCoinFiniteHeadActual
universe us ub uy uo
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]
open scoped ENNReal NNReal BigOperators
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def FairSliceAffineTo {Ω : Type uo} [MeasurableSpace Ω] (P : Y→Measure S)
    (C : Measure S→Measure Ω) : Prop :=
  (∀ y,IsProbabilityMeasure (C (P y))) ∧
  ∀ (r : ℕ→Measure S) (A : Finset ℕ), A.Nonempty → (∀ i,∃ y,P y=r i) →
    C (fairUniformMixture r A)=fairUniformMixture (C ∘ r) A

theorem fairCoin_finite_head_actual (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (M : ℕ) (X : Fin M→Set B) (hX : ∀ m,MeasurableSet (X m))
    (hXd : Pairwise (Disjoint on X))
    (C : (m : Fin M)→Fin (m.val+2)→Set S)
    (γ : (m : Fin M)→Fin (m.val+2)→Measure S)
    (hC : ∀ m j,MeasurableSet (C m j)) (hSub : ∀ m j,C m j⊆p ⁻¹' X m)
    (hDisj : ∀ m,Pairwise (Disjoint on C m))
    (hR : ∀ m j,SupportedBaseRow P p μ (X m) (C m j) (γ m j))
    (ν : B→ℝ) (hν : Measurable ν) (hD : ∀ x,ν x∈Icc (0:ℝ) 1) :
    ∃ T : Measure S→Measure (Bool×S),
      (∀ y,IsProbabilityMeasure (T (P y))) ∧
      (∀ y,(T (P y)).map (p ∘ Prod.snd)=μ) ∧
      (∀ y {C : Set B},MeasurableSet C →
        T ((P y).restrict (p ⁻¹' C))=(T (P y)).restrict ((p ∘ Prod.snd) ⁻¹' C)) ∧
      (∀ y z,overlapDistance (T (P y)) (T (P z))=overlapDistance (P y) (P z)) ∧
      (∀ y z,fairBinaryRisk (P y) (P z)-fairBinaryRisk (T (P y)) (T (P z))≤(∫ x,(ν x)^2 ∂μ)/12) ∧
      ∀ A : Measure S→Measure (Bool×S),FairSliceAffineTo P A→
        ∃ y,(∑ m : Fin M,∫ x in X m,min 1 (ν x*Real.log ((m.val+2:ℕ):ℝ)) ∂μ)/16 ≤
          overlapDistance (T (P y)) (A (P y)) := by
  classical
  let I := (m : Fin M) × Fin (m.val+2)
  let C' : I→Set S := fun j=>C j.1 j.2
  let γ' : I→Measure S := fun j=>γ j.1 j.2
  let X' : I→Set B := fun j=>X j.1
  let m' : Fin M→ℕ := fun m=>m.val+2
  let U := ⋃ m,X m
  have hU : MeasurableSet U := MeasurableSet.iUnion hX
  have hSub' (i : I) : C' i⊆p ⁻¹' U := fun _ hx=>mem_iUnion.mpr ⟨i.1,hSub i.1 i.2 hx⟩
  have hD' : Pairwise (Disjoint on C') := by
    intro i j hij
    by_cases h : i.1=j.1
    · rcases i with ⟨m,i⟩
      rcases j with ⟨n,j⟩
      change m=n at h
      subst n
      have hne : i≠j := fun he=>hij (by rw [he])
      exact hDisj m hne
    · exact disjoint_left.mpr (fun _ hx hy=>disjoint_left.mp (hXd h)
        (hSub i.1 i.2 hx) (hSub j.1 j.2 hy))
  letI (i : I) : IsFiniteMeasure (γ' i) := (hR i.1 i.2).finite hp
  let κ := Measure.sum γ'
  letI : IsFiniteMeasure κ := by dsimp [κ]; rw [Measure.sum_fintype]; infer_instance
  have hκ (i : I) : κ.restrict (C' i)=γ' i := by
    change (Measure.sum γ').restrict (C' i)=γ' i
    rw [Measure.restrict_sum _ (hC i.1 i.2)]
    ext W hW
    rw [Measure.sum_apply _ hW,tsum_eq_single i]
    · congr 1
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hR i.1 i.2).2)
    · intro j h
      have hN : γ' j (C' i)=0 := measure_mono_null
        (fun _ hx hy=>disjoint_left.mp (hD' (Ne.symm h)) hx hy) (hR j.1 j.2).2
      rw [Measure.restrict_eq_zero.mpr hN]
      rfl
  let H := fairFiniteRankTags hp ν hν hD
  let T := fairCarrierEncoder H κ
  have hRec (v : Measure S) [IsFiniteMeasure v] : (T v).map Prod.snd=v :=
    fairCarrierEncoder_recover H κ v
  have hPres (v : Measure S) [IsFiniteMeasure v] (hv : v.map p=μ) : IsProbabilityMeasure (T v) := by
    refine ⟨?_⟩
    have hA := congrArg (fun a : Measure S=>a univ) (hRec v)
    have hB := congrArg (fun a : Measure B=>a univ) hv
    have hC := hA.trans (by
      simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,measure_univ] using hB)
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] using hC
  refine ⟨T,fun y=>hPres (P y) (hP y),?_,?_,?_,?_,?_⟩
  · intro y
    rw [←Measure.map_map hp measurable_snd,hRec,hP]
  · intro y W hW
    exact fairCarrierEncoder_restrict H κ (P y) (hp hW)
  · intro y z
    exact fairCarrierEncoder_isometry H κ (P y) (P z)
  · intro y z
    exact fairFiniteRankTags_gain hp ν hν hD κ (P y) (P z) (hP y) (hP z)
  · intro A hA
    obtain ⟨r,hRp,hRG,hRe⟩ := fairFiniteHead_realize hp hP X hX hXd
      (Classical.choice ‹Nonempty Y›) C γ hC hSub hDisj hR
    letI (i : ℕ) : IsFiniteMeasure (r i) := measure_solidHull_finite hp (hRp i).le
    let N := (M+1).factorial
    let F := Finset.range N
    have hN : 0<N := Nat.factorial_pos _
    have hF : F.Nonempty := Finset.card_pos.mp (by simpa [F] using hN)
    have hv (i : ℕ) : ∃ y,P y=r i := hFull _ (hRG i) (hRp i)
    have hn (m : Fin M) : m' m∣N := Nat.dvd_factorial (by dsimp [m']; omega)
      (by have hm:=m.isLt; dsimp [m']; omega)
    let a := fairUniformMixture r F
    have ha : a.map p=μ := fairUniformMixture_map hp r hRp F hF
    have haY : ∃ y,P y=a := by
      have hh : CountablyGeneratedAC P a := by
        unfold a fairUniformMixture
        apply CountablyGeneratedAC.smul
        exact CountablyGeneratedAC.finset_add F r (fun i _=>hRG i)
      exact hFull _ hh ha
    let W : Set (Bool×S) := fairTagSlab true ∩ (p ∘ Prod.snd) ⁻¹' U
    have hW : MeasurableSet W := (fairTagSlab_measurable true).inter ((hp.comp measurable_snd) hU)
    let K := fun (m : Fin M) x=>min 1 (ν x*Real.log (m' m : ℝ))
    have hK (m : Fin M) : Measurable (K m) := measurable_const.min (hν.mul measurable_const)
    have hKB (m : Fin M) (x : B) : K m x∈Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg (hD x).1 (Real.log_nonneg (by
        have h : 1≤m' m := by dsimp [m']; omega
        exact_mod_cast h))),min_le_left _ _⟩
    have hUμ : μ U=∑ m,μ (X m) := (measure_iUnion hXd hX).trans (tsum_fintype _)
    have hMpos (m : Fin M) : (0:ℝ)<m' m := by dsimp [m']; positivity
    have hMone (m : Fin M) : (1:ℝ)≤m' m := by
      have h : 1≤m' m := by dsimp [m']; omega
      exact_mod_cast h
    have hReport (v : Measure S) [IsFiniteMeasure v] (hv : v.map p=μ)
        (t : I→ℝ) (ht : ∀ i,t i∈Icc (0:ℝ) 1)
        (hvC : ∀ i,v.restrict (C' i)=ENNReal.ofReal (t i) • γ' i)
        (hUV : μ U=∑ i,ENNReal.ofReal (t i)*μ (X' i))
        (s : I→B→ℝ) (hs : ∀ i,Measurable (s i)) (hsB : ∀ i x,s i x∈Icc (0:ℝ) 1)
        (hEq : ∀ i x,x∈C' i→fairFiniteRankLogProfile ν p true x (Real.log (t i))=s i (p x)) :
        (T v W).toReal=∑ i,∫ x in X' i,t i*s i x ∂μ := by
      apply fairLogTag_finiteSheet_readout p hp μ U hU X' C' (fun i=>hC i.1 i.2) hD' hSub' γ'
        (fun i=>(hR i.1 i.2).2) (fun i=>(hR i.1 i.2).1.2)
        (fairFiniteRankLogProfile ν p) (fun _=>0) H rfl κ v hv (fun _=>1) t (fun _=>zero_lt_one) ht _
        hvC _ hUV s hs hsB true hEq
      · intro i
        simpa using hκ i
      · simp
    let tMean := fun i : I=>1/(m' i.1:ℝ)
    have htMean (i : I) : tMean i∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg zero_le_one (hMpos i.1).le,(div_le_one (hMpos i.1)).mpr (hMone i.1)⟩
    have hMeanCut (i : I) : a.restrict (C' i)=ENNReal.ofReal (tMean i) • γ' i :=
      fairFiniteHead_mean_cut N (m' i.1) i.2.val (hn i.1) i.2.isLt hN r (γ' i)
        (hC i.1 i.2) (fun n=>hRe n i.1 i.2)
    have hMeanCover : μ U=∑ i : I,ENNReal.ofReal (tMean i)*μ (X' i) := by
      rw [Fintype.sum_sigma,hUμ]
      apply Finset.sum_congr rfl
      intro m _
      change μ (X m)=∑ j : Fin (m' m),ENNReal.ofReal (1/(m' m:ℝ))*μ (X m)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,one_div,
        ENNReal.ofReal_inv_of_pos (hMpos m),ENNReal.ofReal_natCast,
        ENNReal.mul_inv_cancel (by exact_mod_cast (hMpos m).ne') (by finiteness),one_mul]
    let sMean := fun (i : I) x=>1/2+K i.1 x/8
    have hsMean (i : I) : Measurable (sMean i) := measurable_const.add ((hK i.1).div_const _)
    have hsMeanB (i : I) (x : B) : sMean i x∈Icc (0:ℝ) 1 := by
      have hx := hKB i.1 x
      dsimp [sMean]
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hEqMean (i : I) (x : S) (_ : x∈C' i) :
        fairFiniteRankLogProfile ν p true x (Real.log (tMean i))=sMean i (p x) := by
      simpa only [fairFiniteRankLogProfile,tMean,sMean,K,one_div] using
        fairTwoTagProfile_average (hD (p x)).1 (show 0<m' i.1 by dsimp [m']; omega)
    have hMean := hReport a ha tMean htMean hMeanCut hMeanCover sMean hsMean hsMeanB hEqMean
    have hMean' : (T a W).toReal = (∑ m,(μ (X m)).toReal/2)+
        (∑ m,∫ x in X m,K m x ∂μ)/8 := by
      rw [hMean,Fintype.sum_sigma,Finset.sum_div,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      change (∑ j : Fin (m' m),∫ x in X m,(1/(m' m:ℝ))*(1/2+K m x/8) ∂μ) =
        (μ (X m)).toReal/2+(∫ x in X m,K m x ∂μ)/8
      have hKInt := threshold_real_bounded_integrable (μ.restrict (X m)) (hK m) (hKB m)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,integral_const_mul,←mul_assoc,mul_one_div_cancel
        (hMpos m).ne',one_mul,integral_add (integrable_const _) (hKInt.div_const _),integral_div,
        integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
      ring_nf
      rw [integral_mul_const]
    have hVertex (n : ℕ) : (T (r n) W).toReal=∑ m,(μ (X m)).toReal/2 := by
      let t := fun i : I=>if n%m' i.1=i.2.val then (1:ℝ) else 0
      have ht (i : I) : t i∈Icc (0:ℝ) 1 := by dsimp [t]; split_ifs <;> norm_num
      have htc (i : I) : (r n).restrict (C' i)=ENNReal.ofReal (t i) • γ' i := by
        rw [hRe]
        unfold t m' γ'
        split_ifs <;> simp
      have hone (m : Fin M) (D : ℝ≥0∞) : (∑ j : Fin (m' m),
          (if n%m' m=j.val then D else 0))=D := by
        let j : Fin (m' m) := ⟨n%m' m,Nat.mod_lt _ (by dsimp [m']; omega)⟩
        rw [Finset.sum_eq_single j]
        · simp [j]
        · intro i _ hi
          have hh : n%m' m≠i.val := by intro h; exact hi (Fin.ext h.symm)
          simp [hh]
        · simp
      have hcover : μ U=∑ i : I,ENNReal.ofReal (t i)*μ (X' i) := by
        rw [Fintype.sum_sigma,hUμ]
        apply Finset.sum_congr rfl
        intro m _
        have he (j : Fin (m' m)) :
            ENNReal.ofReal (t ⟨m,j⟩)*μ (X m) = if n%m' m=j.val then μ (X m) else 0 := by
          unfold t
          split_ifs <;> simp
        change μ (X m)=∑ j : Fin (m' m),ENNReal.ofReal (t ⟨m,j⟩)*μ (X m)
        simp_rw [he]
        exact (hone m _).symm
      have hResult := hReport (r n) (hRp n) t ht htc hcover (fun _ _=>1/2)
        (fun _=>measurable_const) (fun _ _=>by norm_num)
        (fun i x _=>by
          unfold fairFiniteRankLogProfile t
          split_ifs <;> simp [Real.log_zero,Real.log_one,fairTwoTagProfile,fairTagClip])
      rw [hResult,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro m _
      let j : Fin (m' m) := ⟨n%m' m,Nat.mod_lt _ (by dsimp [m']; omega)⟩
      rw [Finset.sum_eq_single j]
      · change (∫ x in X m,t ⟨m,j⟩*(1/2) ∂μ)=(μ (X m)).toReal/2
        have hh : t ⟨m,j⟩=1 := by simp [j,t]
        rw [hh,one_mul,integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
        ring
      · intro i _ hi
        change (∫ _ in X m,t ⟨m,i⟩*(1/2) ∂μ)=0
        have hh : t ⟨m,i⟩=0 := by
          unfold t
          exact if_neg (fun h=>hi (Fin.ext h.symm))
        simp [hh]
      · simp
    letI (i : ℕ) : IsProbabilityMeasure (T (r i)) := hPres _ (hRp i)
    letI : IsProbabilityMeasure (T a) := hPres _ ha
    letI (i : ℕ) : IsProbabilityMeasure (A (r i)) := by
      obtain ⟨y,hy⟩ := hv i
      rw [←hy]
      exact hA.1 y
    letI : IsProbabilityMeasure (A a) := by
      obtain ⟨y,hy⟩ := haY
      rw [←hy]
      exact hA.1 y
    have hGap := fairFiniteMenu_eventGap r F hF T A W hW (hA.2 r F hF hv)
      (∑ m,(μ (X m)).toReal/2) ((∑ m,∫ x in X m,K m x ∂μ)/8)
      hMean' (fun i _=>hVertex i)
    rcases hGap with hbar|⟨i,hi,hvtx⟩
    · obtain ⟨y,hy⟩ := haY
      refine ⟨y,?_⟩
      rw [hy]
      have hh : (∑ m,∫ x in X m,K m x ∂μ)/16 = ((∑ m,∫ x in X m,K m x ∂μ)/8)/2 := by ring
      rw [hh]
      exact hbar
    · obtain ⟨y,hy⟩ := hv i
      refine ⟨y,?_⟩
      rw [hy]
      have hh : (∑ m,∫ x in X m,K m x ∂μ)/16 = ((∑ m,∫ x in X m,K m x ∂μ)/8)/2 := by ring
      rw [hh]
      exact hvtx

#print axioms fairCoin_finite_head_actual
end FairCoinFiniteHeadActual

section FairRankActualFiniteLower
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

/-- Exact finite strips of the intrinsic rank tower, not a supplied row chart. -/
theorem PositiveSimplexNormalForm.fairFiniteRankRows
    (hp : Measurable p) {R : ℕ→Set B} (hR : ∀ n,MeasurableSet (R n)) (ha : Antitone R)
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1))) (M : ℕ) :
    ∃ (C : (m : Fin M)→Fin (m.val+2)→Set S)
      (γ : (m : Fin M)→Fin (m.val+2)→Measure S),
      (∀ m j,MeasurableSet (C m j)) ∧
      (∀ m j,C m j⊆p ⁻¹' (R (m.val+2) \ R (m.val+3))) ∧
      (∀ m,Pairwise (Disjoint on C m)) ∧
      ∀ m j,SupportedBaseRow P p μ (R (m.val+2) \ R (m.val+3)) (C m j) (γ m j) := by
  let X (m : Fin M) := R (m.val+2) \ R (m.val+3)
  have hX (m : Fin M) : MeasurableSet (X m) := (hR _).diff (hR _)
  let C (m : Fin M) (j : Fin (m.val+2)) := z.carrier j.val ∩ p ⁻¹' X m
  let γ (m : Fin M) (j : Fin (m.val+2)) := (z.row j.val).restrict (p ⁻¹' X m)
  refine ⟨C,γ,fun m j=>(z.measurableCarrier _).inter (hp (hX m)),
    fun _ _=>inter_subset_right,?_,?_⟩
  · intro m i j hij
    exact (z.disjoint (fun h=>hij (Fin.ext h))).mono inter_subset_left inter_subset_left
  · intro m j
    have hJ : SupportedBaseRow P p μ ((⋃ n,R n \ R (n+1)) ∩ R (j.val+1))
        (z.carrier j.val) (z.row j.val) := ⟨⟨z.generated _,z.marginal _⟩,z.supported _⟩
    obtain ⟨hγ,hz⟩ := hJ.localize hp (hX m) (fun x hx=>
      ⟨mem_iUnion.mpr ⟨m.val+2,hx⟩,ha (show j.val+1≤m.val+2 from j.isLt) hx.1⟩)
    refine ⟨hγ,?_⟩
    have hbase : γ m j (p ⁻¹' X m)ᶜ=0 := by
      rw [←preimage_compl, ←Measure.map_apply hp (hX m).compl,hγ.2,
        Measure.restrict_apply (hX m).compl,compl_inter_self,measure_empty]
    rw [show (C m j)ᶜ=(z.carrier j.val)ᶜ ∪ (p ⁻¹' X m)ᶜ by simp [C,compl_inter]]
    exact measure_union_null hz hbase

/-- The physical lower tests are available on the actual finite-rank head. -/
theorem fairCoin_finite_intrinsic_head (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (M : ℕ)
    (ν : B→ℝ) (hν : Measurable ν) (hD : ∀ x,ν x∈Icc (0:ℝ) 1) :
    ∃ (R : ℕ→Set B), Antitone R ∧ (∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
    ∃ T : Measure S→Measure (Bool×S),
      (∀ y,IsProbabilityMeasure (T (P y))) ∧
      (∀ y,(T (P y)).map (p ∘ Prod.snd)=μ) ∧
      (∀ y {C : Set B},MeasurableSet C →
        T ((P y).restrict (p ⁻¹' C))=(T (P y)).restrict ((p ∘ Prod.snd) ⁻¹' C)) ∧
      (∀ y z,overlapDistance (T (P y)) (T (P z))=overlapDistance (P y) (P z)) ∧
      (∀ y z,fairBinaryRisk (P y) (P z)-fairBinaryRisk (T (P y)) (T (P z))≤(∫ x,(ν x)^2 ∂μ)/12) ∧
      ∀ A : Measure S→Measure (Bool×S),FairSliceAffineTo P A→
        ∃ y,(∑ m : Fin M,∫ x in R (m.val+2) \ R (m.val+3),
          min 1 (ν x*Real.log ((m.val+2:ℕ):ℝ)) ∂μ)/16 ≤
          overlapDistance (T (P y)) (A (P y)) := by
  classical
  obtain ⟨R,hR,hLevel,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFull
  obtain ⟨C,γ,hC,hSub,hDij,hSupp⟩ := z.fairFiniteRankRows hp (fun n=>(hLevel n).1) hR M
  let X (m : Fin M) := R (m.val+2) \ R (m.val+3)
  have hX (m : Fin M) : MeasurableSet (X m) := (hLevel _).1.diff (hLevel _).1
  have hDis : Pairwise (Disjoint on X) := by
    intro m n h
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne (show m.val≠n.val from fun he=>h (Fin.ext he)) with hn|hn
    · exact hx.2 (hR (show m.val+3≤n.val+2 by omega) hy.1)
    · exact hy.2 (hR (show n.val+3≤m.val+2 by omega) hx.1)
  exact ⟨R,hR,hLevel,fairCoin_finite_head_actual hp hP hFull M X hX hDis C γ hC hSub hDij hSupp ν hν hD⟩

#print axioms fairCoin_finite_intrinsic_head
end FairRankActualFiniteLower

section FairAllocationLower
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

theorem fairAllocationLower_cutoff {R : ℕ→Set B} (hR : Antitone R)
    (hM : ∀ n,MeasurableSet (R n)) (ν : B→ℝ) (hν : Measurable ν) (hD : ∀ x,ν x∈Icc (0:ℝ) 1)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ M : ℕ, (Real.log 2)*(∫ x in fairFiniteRankPart R,min 1 (fairFiniteRankLogTwo R x*ν x) ∂μ) - δ ≤
      ∑ m : Fin M,∫ x in fairFiniteRankStratum R m.val,min 1 (ν x*Real.log ((m.val+2:ℕ):ℝ)) ∂μ := by
  let L := fairFiniteRankLogTwo R
  let w := fun x => min 1 (L x*ν x)
  let X := fairFiniteRankStratum R
  let V := fairFiniteRankPart R
  have hX (n : ℕ) : MeasurableSet (X n) := (hM _).diff (hM _)
  have hLm : Measurable L := Measurable.tsum (fun i=>measurable_const.indicator (hX i))
  have hwb (x : B) : w x∈Icc (0:ℝ) 1 := by
    refine ⟨le_min zero_le_one (mul_nonneg ?_ (hD x).1),min_le_left _ _⟩
    apply tsum_nonneg
    intro n
    by_cases hn : x∈X n
    · rw [Set.indicator_of_mem hn]
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤n+2 by omega)))
        (Real.log_nonneg (by norm_num))
    · simp [X] at hn
      simp [hn]
  have hwi := threshold_real_bounded_integrable (μ.restrict V) (measurable_const.min (hLm.mul hν)) hwb
  have hsum := (hasSum_integral_iUnion hX (fairFiniteRankStratum_disjoint hR) hwi).mul_left (Real.log 2)
  have hconv := hsum.tendsto_sum_nat
  have hNear := hconv.eventually (lt_mem_nhds (sub_lt_self ((Real.log 2)*(∫ x in V,w x ∂μ)) hδ))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hNear
  use N
  have hNear' := hN N le_rfl
  change Real.log 2*(∫ x in V,w x ∂μ)-δ < ∑ m∈Finset.range N, Real.log 2*(∫ x in X m,w x ∂μ) at hNear'
  apply hNear'.le.trans
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro m _
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogone : Real.log 2≤1 := by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  rw [←integral_const_mul]
  have hInt : Integrable (fun x=>Real.log 2*w x) (μ.restrict (X m.val)) :=
    (threshold_real_bounded_integrable _ (measurable_const.min (hLm.mul hν)) hwb).const_mul _
  have hInt' : Integrable (fun x=>min 1 (ν x*Real.log ((m.val+2:ℕ):ℝ))) (μ.restrict (X m.val)) := by
    apply threshold_real_bounded_integrable _ (measurable_const.min (hν.mul measurable_const))
    intro x
    exact ⟨le_min zero_le_one (mul_nonneg (hD x).1 (Real.log_nonneg
      (by exact_mod_cast (show 1≤m.val+2 by omega)))),min_le_left _ _⟩
  apply integral_mono_ae hInt hInt'
  filter_upwards [ae_restrict_mem (hX m.val)] with x hx
  refine le_min ((mul_le_mul_of_nonneg_left (hwb x).2 hlog.le).trans (by simpa using hlogone)) ?_
  calc
    _ ≤ Real.log 2*(L x*ν x) := mul_le_mul_of_nonneg_left (min_le_right _ _) hlog.le
    _ = _ := by rw [show L x=_ from fairFiniteRankLogTwo_spec hR hx]; field_simp [hlog.ne']

/-- Actual Brier-protected encoders approximate every square-budget allocation
test on the full finite-rank part of one intrinsic rank tower. -/
theorem fairCoin_finite_allocation_lower (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1))) :
    ∀ (ε δ : ℝ), 0≤ε → 0<δ →
      ∀ (ν : B→ℝ), Measurable ν → (∀ x,ν x∈Icc (0:ℝ) 1) →
      (∀ x∉fairFiniteRankPart R,ν x=0) → (∫ x in fairFiniteRankPart R,(ν x)^2 ∂μ)≤ε →
    ∃ T : Measure S→Measure (Bool×S),
      (∀ y,IsProbabilityMeasure (T (P y))) ∧
      (∀ y,(T (P y)).map (p ∘ Prod.snd)=μ) ∧
      (∀ y {C : Set B},MeasurableSet C →
        T ((P y).restrict (p ⁻¹' C))=(T (P y)).restrict ((p ∘ Prod.snd) ⁻¹' C)) ∧
      (∀ y z,overlapDistance (T (P y)) (T (P z))=overlapDistance (P y) (P z)) ∧
      (∀ y z,fairBinaryRisk (P y) (P z)-fairBinaryRisk (T (P y)) (T (P z))≤ε) ∧
      ∀ A : Measure S→Measure (Bool×S),FairSliceAffineTo P A→
        ∃ y,(Real.log 2)/16*(∫ x in fairFiniteRankPart R,min 1 (fairFiniteRankLogTwo R x*ν x) ∂μ)-δ ≤
          overlapDistance (T (P y)) (A (P y)) := by
  classical
  intro ε δ hε hδ ν hν hD hV hεD
  obtain ⟨M,hM⟩ := fairAllocationLower_cutoff (μ:=μ) hR (fun n=>(hLevel n).1) ν hν hD
    (show 0<16*δ by positivity)
  obtain ⟨C,γ,hC,hSub,hDij,hSupp⟩ := z.fairFiniteRankRows hp (fun n=>(hLevel n).1) hR M
  let X (m : Fin M) := fairFiniteRankStratum R m.val
  have hX (m : Fin M) : MeasurableSet (X m) := (hLevel _).1.diff (hLevel _).1
  have hV' : MeasurableSet (fairFiniteRankPart R) := MeasurableSet.iUnion (fun m=>(hLevel _).1.diff (hLevel _).1)
  have hDis : Pairwise (Disjoint on X) :=
    (fairFiniteRankStratum_disjoint hR).comp_of_injective Fin.val_injective
  obtain ⟨T,hTm,hTp,hTc,hTi,hTg,hTA⟩ := fairCoin_finite_head_actual hp hP hFull M X hX hDis C γ hC hSub hDij hSupp ν hν hD
  have hbudget : (∫ x,(ν x)^2 ∂μ)≤ε := by
    rw [←integral_indicator hV'] at hεD
    convert hεD using 2
    funext x
    by_cases hx : x∈fairFiniteRankPart R
    · simp [hx]
    · simp [hx,hV x hx]
  refine ⟨T,hTm,hTp,hTc,hTi,fun y j=>(hTg y j).trans (by linarith),?_⟩
  intro A hA
  obtain ⟨y,hy⟩ := hTA A hA
  exact ⟨y,by linarith⟩

#print axioms fairCoin_finite_allocation_lower
end FairAllocationLower

section AffinePhaseTools
set_option maxHeartbeats 500000

/-- The exact lower test is simultaneous against every affine competitor:
only the unconditioned finite-mixture identity for its actual laws is read. -/
theorem fairPhysicalPhase_lower_affine_nonempty {S Ω J : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [Fintype J] [Nonempty J] (r : ℕ→Measure S) (T C : Measure S→Measure Ω)
    (W : J→Set Ω) (hW : ∀ j,MeasurableSet (W j)) (n : J→ℕ) (hN : ∀ j,0<n j)
    (hDisj : Pairwise (Disjoint on W)) (b : ℝ)
    (hFiniteT : ∀ A,IsFiniteMeasure (T (fairUniformMixture r A)))
    (hFiniteC : ∀ A, A.Nonempty → IsFiniteMeasure (C (fairUniformMixture r A)))
    (hFiniteR : ∀ i,IsFiniteMeasure (C (r i)))
    (hMassC : ∀ i,C (r i) univ≤1)
    (hAffine : ∀ A : Finset ℕ, A.Nonempty →
      C (fairUniformMixture r A)=fairUniformMixture (C ∘ r) A)
    (hPeak : ∀ j A, A.card=n j → b≤(T (fairUniformMixture r A) (W j)).toReal) :
    ∃ A : Finset ℕ, A.Nonempty ∧
      b-1/(Fintype.card J:ℝ)≤overlapDistance (T (fairUniformMixture r A)) (C (fairUniformMixture r A)) := by
  let v := fun i j=>(C (r i) (W j)).toReal
  have hv (i : ℕ) : ∑ j,v i j≤1 := by
    letI := hFiniteR i
    have he : ∑ j,C (r i) (W j) = C (r i) (⋃ j,W j) := by rw [measure_iUnion hDisj hW,tsum_fintype]
    have hf : ∑ j,v i j=(C (r i) (⋃ j,W j)).toReal := by
      rw [←he,ENNReal.toReal_sum (fun j _=>measure_ne_top _ _)]
    rw [hf]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans (hMassC i))).trans_eq ENNReal.toReal_one
  obtain ⟨j,A,hA,hValues⟩ := fairPhaseInfiniteWitness v hv n
  have H : A.Nonempty := Finset.card_pos.mp (hA.symm ▸ hN j)
  refine ⟨A,H,?_⟩
  letI : IsFiniteMeasure (T (fairUniformMixture r A)) := hFiniteT A
  letI : IsFiniteMeasure (C (fairUniformMixture r A)) := hFiniteC A H
  letI (i : ℕ) : IsFiniteMeasure ((C ∘ r) i) := hFiniteR i
  have hC : (C (fairUniformMixture r A) (W j)).toReal≤1/(Fintype.card J:ℝ) := by
    rw [hAffine A H,fairUniformMixture_event _ _ (hW j)]
    have hCard : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr H
    apply (div_le_iff₀ hCard).mpr
    calc
      _ ≤ ∑ i∈A,1/(Fintype.card J:ℝ) := Finset.sum_le_sum (fun i hi=>hValues i hi)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact (sub_le_sub (hPeak j A hA) hC).trans
    (fairOverlap_lower_event _ _ (hW j))

#print axioms fairPhaseInfiniteWitness
#print axioms fairPhysicalPhase_lower_affine_nonempty
end AffinePhaseTools

section CalibratedTagPeakLaws
variable {S B J : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J]
open scoped ENNReal NNReal BigOperators
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

theorem fairCalibratedTag_uniform_peak (p : S→B) (hp : Measurable p)
    (U : Set B) (hU : MeasurableSet U) (μ : Measure B) [IsFiniteMeasure μ]
    (u r : ℕ→Measure S) [∀ i,IsFiniteMeasure (u i)] [∀ i,IsFiniteMeasure (r i)]
    (C : ℕ→Set S) (hC : ∀ i,MeasurableSet (C i)) (hSub : ∀ i,C i⊆p ⁻¹' U)
    (hDisj : Pairwise (Disjoint on C)) (hU' : ∀ i,u i (C i)ᶜ=0)
    (hMarg : ∀ i,(u i).map p=μ.restrict U)
    (hR : ∀ i j,(r i).restrict (C j)=if i=j then u j else 0)
    (c : S→ℝ) (hc : ∀ i x,x∈C i→c x=Real.log (fairRowScale i))
    (profiles : J→S→ℝ→ℝ) (H : FairPhysicalTags S J) (hH : H.weight=fairPhysicalLogWeight profiles c)
    (κ : Measure S) [IsFiniteMeasure κ] (hκ : ∀ i,κ.restrict (C i)=ENNReal.ofReal (fairRowScale i) • u i)
    (j : J) (A : Finset ℕ) (hA : A.Nonempty) (b : ℝ) (hb : 0≤b)
    (hPeak : ∀ x∈⋃ i,C i,profiles j x (Real.log (1/(A.card:ℝ)))=b) :
    b*(μ U).toReal ≤
      (fairCarrierEncoder H κ (fairUniformMixture r A) (fairTagSlab j ∩ (p ∘ Prod.snd) ⁻¹' U)).toReal := by
  classical
  let a := fairUniformMixture r A
  let t : ℝ := 1/(A.card:ℝ)
  let Z := ⋃ i ∈ A,C i
  have ht : 0<t := by
    dsimp [t]
    exact div_pos zero_lt_one (by exact_mod_cast Finset.card_pos.mpr hA)
  have hZm : MeasurableSet Z := A.finite_toSet.measurableSet_biUnion (fun i _=>hC i)
  have hZS : Z⊆p ⁻¹' U := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    exact hSub i hi
  have hMass (i : ℕ) : u i univ=μ U := by
    have hh := congrArg (fun v : Measure B=>v univ) (hMarg i)
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] using hh
  have hCast (i : ℕ) (hi : i∈A) : fairCarrierTag H κ a j (C i)=ENNReal.ofReal (t*b)*μ U := by
    have h := fairLogTag_calibrated_row_piece profiles c H hH κ a (u i) (hC i) (fairRowScale i) t
      (fairRowScale_pos i) ht (hκ i) (fairUniformMixture_cut r u C hC hR A hi) (hc i) j b hb
      (fun x hx=>hPeak x (mem_iUnion.mpr ⟨i,hx⟩))
    have hh := congrArg (fun v : Measure S=>v univ) h
    simpa only [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,hMass] using hh
  change b*(μ U).toReal≤
    (fairTaggedLaw (fairCarrierTag H κ a) (fairTagSlab j ∩ Prod.snd ⁻¹' (p ⁻¹' U))).toReal
  rw [fairTaggedLaw_readout_event _ j (hp hU)]
  refine le_trans ?_ (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hZS))
  have hDisj' : Set.PairwiseDisjoint (↑A) C := fun i _ j _ hij=>hDisj hij
  have hMassZ : fairCarrierTag H κ a j Z= (A.card:ℝ≥0∞)*(ENNReal.ofReal (t*b)*μ U) := by
    dsimp [Z]
    rw [measure_biUnion_finset hDisj' (fun i _=>hC i),Finset.sum_congr rfl hCast,Finset.sum_const,
      nsmul_eq_mul]
  rw [hMassZ,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (mul_nonneg ht.le hb)]
  have hA' : (0:ℝ)<A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have hExact : (A.card:ℝ)*t=1 := by dsimp [t]; field_simp
  rw [←mul_assoc,←mul_assoc,hExact,one_mul]

#print axioms fairCalibratedTag_uniform_peak
end CalibratedTagPeakLaws

section PrintedFairCoinInfinitePart
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
variable {d : ℕ} [MeasurableSpace (Fin d)] [MeasurableSingletonClass (Fin d)]
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open scoped ENNReal NNReal BigOperators

def fairSliceAffine (P : Y→Measure S) (C : Measure S→Measure (Fin d×S)) : Prop :=
  (∀ y,IsProbabilityMeasure (C (P y))) ∧
  ∀ (r : ℕ→Measure S) (A : Finset ℕ), A.Nonempty → (∀ i,∃ y,P y=r i) →
    C (fairUniformMixture r A)=fairUniformMixture (C ∘ r) A

/-- The sharp infinite-row obstruction in 12.4.1, with precisely one
physical marked encoder for all competitors and every pair of source
laws at the prescribed tolerance. The witnesses only use finite
averages of available full rows. -/
theorem fairCoin_infinite_part_physical (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (U : Set B) (hU : MeasurableSet U) (hinf : EventInfiniteRank P p μ univ U)
    (hd : 0<d) (ζ : ℝ) (hζ : ζ∈Ioc (0:ℝ) 1) (ε : ℝ) (hε : 0<ε) :
    ∃ T : Measure S→Measure (Fin d×S),
      (∀ y,IsProbabilityMeasure (T (P y))) ∧
      (∀ y,(T (P y)).map (p ∘ Prod.snd)=μ) ∧
      (∀ y {C : Set B},MeasurableSet C →
        T ((P y).restrict (p ⁻¹' C))=(T (P y)).restrict ((p ∘ Prod.snd) ⁻¹' C)) ∧
      (∀ y z,overlapDistance (T (P y)) (T (P z))=overlapDistance (P y) (P z)) ∧
      (∀ y z,fairBinaryRisk (P y) (P z)-fairBinaryRisk (T (P y)) (T (P z))≤ε) ∧
      ∀ A : Measure S→Measure (Fin d×S),fairSliceAffine P A→
        ∃ y,(μ U).toReal*(1-ζ)-1/(d:ℝ)≤overlapDistance (T (P y)) (A (P y)) := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hMassP (y : Y) : (P y) univ=1 := by
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,measure_univ] using
      congrArg (fun v : Measure B=>v univ) (hP y)
  obtain ⟨C,hSub,hC,hDisj,u,hU'⟩ :=
    infiniteRank_disjoint_rows P hp μ hP hFull MeasurableSet.univ hU hinf
  have hSub' (i : ℕ) : C i⊆p ⁻¹' U := (hSub i).trans inter_subset_right
  letI (i : ℕ) : IsFiniteMeasure (u i) := (hU' i).finite hp
  have hMarg (i : ℕ) : (u i).map p=μ.restrict U := (hU' i).1.2
  have hNull (i : ℕ) : u i (C i)ᶜ=0 := (hU' i).2
  have hUnit (i : ℕ) : u i univ≤1 := by
    have h := congrArg (fun v : Measure B=>v univ) (hMarg i)
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at h
    rw [h,←measure_univ (μ:=μ)]
    exact measure_mono (subset_univ _)
  obtain ⟨r,hRp,hRG,hRe⟩ :=
    fairRowsComplementFill hp hP hU (Classical.choice ‹Nonempty Y›) u C hC hSub' hDisj hU'
  letI (i : ℕ) : IsFiniteMeasure (r i) := measure_solidHull_finite hp (hRp i).le
  have hR (i : ℕ) : ∃ y,P y=r i := hFull _ (hRG i) (hRp i)
  let κ := fairRowsCarrier u
  letI : IsFiniteMeasure κ := fairRowsCarrier_finite u 1 ENNReal.one_ne_top hUnit
  have hκ (i : ℕ) : κ.restrict (C i)=ENNReal.ofReal (fairRowScale i) • u i :=
    fairRowsCarrier_cut u C hC hDisj hNull i
  obtain ⟨c,hc,hCx⟩ := fairRowsLogScale_measurable C hC hDisj
  let m := ζ/(d:ℝ)
  have hm : 0<m := div_pos hζ.1 hdR
  let b := min m (Real.sqrt (ε*m/(d:ℝ)))
  have hb : 0<b := lt_min hm (Real.sqrt_pos.2 (by positivity))
  obtain ⟨M,hM,hML,hInc⟩ := fairPhaseLogProfile_eventualMonotone hd hζ b hb
  let L := 2/((M:ℝ)*Real.log 2)
  have hL : 0≤L := by dsimp [L]; positivity
  have hL' : L≤m := hML.trans (min_le_left _ _)
  have hRisk : (d:ℝ)*L^2/m≤ε := by
    have hlo : L≤Real.sqrt (ε*m/(d:ℝ)) := hML.trans (min_le_right _ _)
    have he := pow_le_pow_left₀ hL hlo 2
    rw [Real.sq_sqrt (by positivity : 0≤ε*m/(d:ℝ))] at he
    apply (div_le_iff₀ hm).mpr
    have hh := mul_le_mul_of_nonneg_left he hdR.le
    have ht : (d:ℝ)*(ε*m/(d:ℝ))=ε*m := by field_simp
    exact hh.trans_eq ht
  let q := fun (j : Fin d) (_ : S) (t : ℝ)=>fairPhaseLogProfile d ζ M t j
  have hq (j : Fin d) : Measurable (uncurry (q j)) := by
    have hCont : Continuous (fun t : ℝ=> fairPhaseLogProfile d ζ M t j) := by
      unfold fairPhaseLogProfile fairGridTag fairGridPhase fairTagClip
      fun_prop
    exact hCont.measurable.comp measurable_snd
  have hFloor (j : Fin d) (x : S) (t : ℝ) : m≤q j x t := fairGridTag_floor hζ.2 _ j
  have hLip (j : Fin d) (x : S) (t s : ℝ) : |q j x t-q j x s|≤L*|t-s| :=
    fairPhaseLogProfile_slope hM ⟨hζ.1.le,hζ.2⟩ t s j
  have hSum (x : S) (t : ℝ) : ∑ j,q j x t=1 := fairGridTag_sum hd ζ _
  let j₀ : Fin d := ⟨0,hd⟩
  let w : Fin d→ℝ≥0 := fun j=>if j=j₀ then 1 else 0
  have hw : ∑ j,w j=1 := by simp [w]
  let H := FairPhysicalTags.ofLogProfile q c hq hc L m hL hL' hFloor hLip hSum w hw
  let T := fairCarrierEncoder H κ
  have hRec (v : Measure S) [IsFiniteMeasure v] : (T v).map Prod.snd=v :=
    fairCarrierEncoder_recover H κ v
  refine ⟨T,?_,?_,?_,?_,?_,?_⟩
  · intro y
    refine ⟨?_⟩
    have h := congrArg (fun a : Measure S=>a univ) (hRec (P y))
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,hMassP] using h
  · intro y
    rw [←Measure.map_map hp measurable_snd,hRec,hP]
  · intro y C hC
    exact fairCarrierEncoder_restrict H κ (P y) (hp hC)
  · intro y z
    exact fairCarrierEncoder_isometry H κ (P y) (P z)
  · intro y z
    have hh := fairCarrierLog_encoder_gain_bound q c hq hc L m hL hm hL' hFloor hLip hSum
      w hw κ (P y) (P z)
    change fairBinaryRisk (P y) (P z)-fairBinaryRisk (T (P y)) (T (P z))≤_ at hh
    rw [Fintype.card_fin,hMassP,hMassP,ENNReal.toReal_one,show (1:ℝ)+1=2 by norm_num,div_mul_cancel₀ _ (by norm_num)] at hh
    exact hh.trans hRisk
  · intro A hA
    let n := fun j : Fin d=>2^(j.val*M)
    have hN (j : Fin d) : 0<n j := by dsimp [n]; positivity
    let W := fun j : Fin d=>fairTagSlab (S:=S) j ∩ (p ∘ Prod.snd) ⁻¹' U
    have hW (j : Fin d) : MeasurableSet (W j) :=
      (fairTagSlab_measurable j).inter ((hp.comp measurable_snd) hU)
    have hWd : Pairwise (Disjoint on W) := fun i j hij=>
      ((fairTagSlab_disjoint (S:=S) (J:=Fin d)) hij).mono inter_subset_left inter_subset_left
    have hYa (F : Finset ℕ) (hF : F.Nonempty) : ∃ y,P y=fairUniformMixture r F := by
      have hG : CountablyGeneratedAC P (fairUniformMixture r F) := by
        unfold fairUniformMixture
        apply CountablyGeneratedAC.smul
        exact CountablyGeneratedAC.finset_add F r (fun i _=>hRG i)
      exact hFull _ hG (fairUniformMixture_map hp r hRp F hF)
    have hAF (F : Finset ℕ) (hF : F.Nonempty) : IsFiniteMeasure (A (fairUniformMixture r F)) := by
      obtain ⟨y,hy⟩ := hYa F hF
      rw [←hy]
      letI := hA.1 y
      infer_instance
    have hAR (i : ℕ) : IsFiniteMeasure (A (r i)) := by
      obtain ⟨y,hy⟩ := hR i
      rw [←hy]
      letI := hA.1 y
      infer_instance
    have hAM (i : ℕ) : A (r i) univ≤1 := by
      obtain ⟨y,hy⟩ := hR i
      rw [←hy]
      letI := hA.1 y
      rw [measure_univ]
    have hPeak (j : Fin d) (F : Finset ℕ) (hFn : F.card=n j) :
        ((μ U).toReal*(1-ζ))≤(T (fairUniformMixture r F) (W j)).toReal := by
      have hF : F.Nonempty := Finset.card_pos.mp (hFn.symm ▸ hN j)
      have h : ∀ x∈⋃ i,C i,q j x (Real.log (1/(F.card:ℝ)))=1-ζ+ζ/(d:ℝ) := by
        intro x _
        have hEqual : (F.card:ℝ)=(2:ℝ)^(j.val*M) := by exact_mod_cast hFn
        simpa only [q,hEqual,one_div] using fairPhaseLogProfile_peak hM ζ j
      have hL := fairCalibratedTag_uniform_peak p hp U hU μ u r C hC hSub' hDisj hNull hMarg hRe
        c hCx q H rfl κ hκ j F hF (1-ζ+ζ/(d:ℝ)) (by
          exact add_nonneg (sub_nonneg.mpr hζ.2) (div_nonneg hζ.1.le hdR.le)) h
      exact (by nlinarith [mul_nonneg (div_nonneg hζ.1.le hdR.le) (ENNReal.toReal_nonneg (a:=μ U))] :
        (μ U).toReal*(1-ζ)≤(1-ζ+ζ/(d:ℝ))*(μ U).toReal).trans hL
    obtain ⟨F,hF,hbound⟩ := fairPhysicalPhase_lower_affine_nonempty r T A W hW n hN hWd
      ((μ U).toReal*(1-ζ)) (fun _=>fairTaggedLaw_finite _) hAF hAR hAM
      (fun F hF=>hA.2 r F hF hR) hPeak
    obtain ⟨y,hy⟩ := hYa F hF
    exact ⟨y,by simpa only [Fintype.card_fin,←hy] using hbound⟩

#print axioms fairCoin_infinite_part_physical
end PrintedFairCoinInfinitePart

section FairBrierZeroWeightedTests
universe us uo uy
variable {S : Type us} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
set_option maxHeartbeats 650000
set_option linter.style.haveILetI false

theorem fairPriorWeightedMeet_continuousOn {S : Type*} [MeasurableSpace S]
    (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    ContinuousOn (fairPriorWeightedMeet a b) (Icc (0:ℝ) 1) := by
  let p := fairBinaryPosterior a b
  let f (t : ℝ) (x : S) := min (t*p x) ((1-t)*(1-p x))
  have he : Set.EqOn (fairPriorWeightedMeet a b) (fun t=>∫ x,f t x ∂(a+b)) (Icc 0 1) :=
    fun _ ht=>fairPriorWeightedMeet_integral _ _ _ ht
  refine (continuousOn_of_dominated (bound:=fun _=>1) ?_ ?_ (integrable_const _) ?_).congr he
  · intro t ht
    have h := fairBinaryPosterior_measurable a b
    exact ((measurable_const.mul h).min (measurable_const.mul (measurable_const.sub h))).aestronglyMeasurable
  · intro t ht
    apply ae_of_all
    intro x
    have hp := fairBinaryPosterior_bounds a b x
    have h₀ : 0≤f t x := le_min (mul_nonneg ht.1 hp.1)
      (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hp.2))
    rw [Real.norm_eq_abs,abs_of_nonneg h₀]
    exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hp.2 ht.1).trans (by simpa using ht.2))
  · apply ae_of_all
    intro x
    exact ((continuous_id.mul continuous_const).min
      ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn

/-- A nonnegative continuous reading cannot hide a positive value at an
interior prior from its zero integral. -/
theorem fairZeroContinuousPrior (g : ℝ→ℝ) (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (hn : ∀ t∈Icc (0:ℝ) 1,0≤g t)
    (hi : IntegrableOn g (Ioc (0:ℝ) 1)) (h : (∫ x in Ioc (0:ℝ) 1,g x)=0)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) : g t=0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hp : 0≤ᵐ[μ] g := (ae_restrict_mem measurableSet_Ioc).mono (fun _ hx=>hn _ ⟨hx.1.le,hx.2⟩)
  have heq := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp h
  by_contra hc
  have ht0 : 0<g t := lt_of_le_of_ne (hn _ ⟨ht.1.le,ht.2.le⟩) (Ne.symm hc)
  have hN : {x | 0<g x}∈𝓝 t := by
    have hcont := (hg t ⟨ht.1.le,ht.2.le⟩).continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact hcont.preimage_mem_nhds (Ioi_mem_nhds ht0)
  obtain ⟨δ,hδ,hBd⟩ := Metric.mem_nhds_iff.mp (inter_mem hN (Ioo_mem_nhds ht.1 ht.2))
  have hS : Metric.ball t δ⊆Ioc (0:ℝ) 1 := fun _ hx=>
    ⟨(hBd hx).2.1,(hBd hx).2.2.le⟩
  have hPos : 0<μ (Metric.ball t δ) := by
    change 0<(volume.restrict (Ioc (0:ℝ) 1)) (Metric.ball t δ)
    rw [Measure.restrict_eq_self volume hS]
    rw [Real.volume_ball]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hZero : μ (Metric.ball t δ)=0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact heq.mono (fun x h₀ hx=> (ne_of_gt (hBd hx).1) h₀)
  exact hPos.ne' hZero

theorem fairBrierZero_exact_weighted_prior (D : PositiveBandArrow T P)
    (hMass : ∀ (u : Measure Ω) [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC T a) (hb : CountablyGeneratedAC T b)
    (h : letI := D.finite a ha; letI := D.finite b hb
      fairBinaryRisk (D.map a) (D.map b)=fairBinaryRisk a b)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    fairPriorWeightedMeet (D.map a) (D.map b) t=fairPriorWeightedMeet a b t := by
  letI : IsFiniteMeasure (D.map a) := D.finite a ha
  letI : IsFiniteMeasure (D.map b) := D.finite b hb
  let e := fun α=>fairPriorWeightedMeet (D.map a) (D.map b) α-fairPriorWeightedMeet a b α
  have hC : ContinuousOn e (Icc (0:ℝ) 1) := (fairPriorWeightedMeet_continuousOn _ _).sub
    (fairPriorWeightedMeet_continuousOn _ _)
  have hI := (fairPriorWeightedMeet_integrable (D.map a) (D.map b)).sub (fairPriorWeightedMeet_integrable a b)
  have hn : ∀ t,0≤e t := fun t=>sub_nonneg.mpr (fairPriorWeightedMeet_positiveArrow_mono D hMass ha hb t)
  have h0 : (∫ x in Ioc (0:ℝ) 1,e x)=0 := by
    change (∫ x in Ioc (0:ℝ) 1,
      fairPriorWeightedMeet (D.map a) (D.map b) x-fairPriorWeightedMeet a b x)=0
    rw [integral_sub (fairPriorWeightedMeet_integrable _ _) (fairPriorWeightedMeet_integrable _ _),
      ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      ←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      ←fairPriorWeightedMeet_fairRisk,←fairPriorWeightedMeet_fairRisk,h,sub_self]
  exact sub_eq_zero.mp (fairZeroContinuousPrior e hC (fun t _=>hn t) hI h0 ht)

#print axioms fairBrierZero_exact_weighted_prior
end FairBrierZeroWeightedTests

section FairExactRecordedWeightedVariation
universe us uo uy
variable {S : Type us} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
set_option maxHeartbeats 620000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairDecoder_signedVariation_order (D : PositiveBandArrow T P) (s : signedGeneratedBand T) :
    (D.signedVal s).totalVariation≤D.map s.val.totalVariation := by
  let p := s.val.toJordanDecomposition.posPart
  let n := s.val.toJordanDecomposition.negPart
  have hs := (signed_parts_sum T s.val).mp s.property
  letI : IsFiniteMeasure (D.map p) := D.finite _ hs.1
  letI : IsFiniteMeasure (D.map n) := D.finite _ hs.2
  change ((D.map p).toSignedMeasure-(D.map n).toSignedMeasure).totalVariation≤D.map (p+n)
  rw [D.add,SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

theorem fairDecoder_exact_weightedVariation (D : PositiveBandArrow T P)
    (hMass : ∀ u [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC T a) (hb : CountablyGeneratedAC T b)
    (h : (D.map a⊓D.map b) univ=(a⊓b) univ) :
    letI := D.finite a ha
    letI := D.finite b hb
    D.map (a.toSignedMeasure-b.toSignedMeasure).totalVariation =
      ((D.map a).toSignedMeasure-(D.map b).toSignedMeasure).totalVariation := by
  letI : IsFiniteMeasure (D.map a) := D.finite _ ha
  letI : IsFiniteMeasure (D.map b) := D.finite _ hb
  let z : signedGeneratedBand T :=
    ⟨a.toSignedMeasure-b.toSignedMeasure,signed_diff_mem T a b ha hb⟩
  have hz : D.signedVal z = (D.map a).toSignedMeasure-(D.map b).toSignedMeasure :=
    D.signedVal_diff z a b ha hb rfl
  letI : IsFiniteMeasure (D.map z.val.totalVariation) :=
    D.finite _ ((signedGeneratedBand_mem_iff T z.val).mp z.property)
  refine (Measure.eq_of_le_of_measure_univ_eq ?_ ?_).symm
  · exact (hz ▸ fairDecoder_signedVariation_order D z)
  · rw [←hz]
    change (D.signedVal z).totalVariation univ = D.map z.val.totalVariation univ
    rw [hMass _ ((signedGeneratedBand_mem_iff T z.val).mp z.property),hz]
    have hi := finite_signed_diff_TV_add_meet (D.map a) (D.map b)
    have hj := finite_signed_diff_TV_add_meet a b
    rw [h,hMass a ha,hMass b hb,hj.symm] at hi
    exact (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)).mp hi

/-- Zero fair Brier gain forces every positive normalized binary prior to
preserve the full decoded variation measure, rather than just its mass. -/
theorem fairBrierZero_preserves_decoded_weightedVariation (D : PositiveBandArrow T P)
    (hMass : ∀ u [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC T a) (hb : CountablyGeneratedAC T b)
    (h : letI := D.finite a ha; letI := D.finite b hb
      fairBinaryRisk (D.map a) (D.map b)=fairBinaryRisk a b)
    (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    let a' := ENNReal.ofReal t • a
    let b' := ENNReal.ofReal (1-t) • b
    letI := a.smul_finite (c:=ENNReal.ofReal t) ENNReal.ofReal_ne_top
    letI := b.smul_finite (c:=ENNReal.ofReal (1-t)) ENNReal.ofReal_ne_top
    letI := D.finite a' (ha.smul _)
    letI := D.finite b' (hb.smul _)
    D.map (a'.toSignedMeasure-b'.toSignedMeasure).totalVariation =
      ((D.map a').toSignedMeasure-(D.map b').toSignedMeasure).totalVariation := by
  let a' := ENNReal.ofReal t • a
  let b' := ENNReal.ofReal (1-t) • b
  letI : IsFiniteMeasure a' := a.smul_finite ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure b' := b.smul_finite ENNReal.ofReal_ne_top
  have ha' : CountablyGeneratedAC T a' := ha.smul _
  have hb' : CountablyGeneratedAC T b' := hb.smul _
  letI : IsFiniteMeasure (D.map a') := D.finite _ ha'
  letI : IsFiniteMeasure (D.map b') := D.finite _ hb'
  have hP := fairBrierZero_exact_weighted_prior D hMass a b ha hb h ht
  apply fairDecoder_exact_weightedVariation D hMass a' b' ha' hb'
  have hA : D.map a'=ENNReal.ofReal t • D.map a := D.smul t.toNNReal a
  have hB : D.map b'=ENNReal.ofReal (1-t) • D.map b := D.smul (1-t).toNNReal b
  rw [hA,hB]
  apply (ENNReal.toReal_eq_toReal_iff' (by
    letI : IsFiniteMeasure (D.map a) := D.finite _ ha
    letI : IsFiniteMeasure (ENNReal.ofReal t • D.map a) := (D.map a).smul_finite ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top (measure_ne_top (ENNReal.ofReal t • D.map a) _) ((inf_le_left : (ENNReal.ofReal t • D.map a ⊓ ENNReal.ofReal (1-t) • D.map b)≤_) univ)) (measure_ne_top _ _)).mp
  exact hP

#print axioms fairBrierZero_preserves_decoded_weightedVariation
end FairExactRecordedWeightedVariation


section FairZeroScaledReadout
universe us uo uy uk
variable {S : Type us} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable {D : PositiveBandArrow T P}
variable {K : Set S→Type uk} {G : (C : Set S)→K C→Measure Ω}
variable [∀ C i,IsFiniteMeasure (G C i)]
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem fairBinaryRisk_congr_pair {X : Type*} [MeasurableSpace X]
    {a a' b b' : Measure X} [IsFiniteMeasure a] [IsFiniteMeasure a']
    [IsFiniteMeasure b] [IsFiniteMeasure b'] (ha : a=a') (hb : b=b') :
    fairBinaryRisk a b=fairBinaryRisk a' b' := by
  subst a'
  subst b'
  rfl

theorem fairDecoder_scaled_meet_for_prior (hRead : ExactProjectionReadout G D)
    (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC T a) (hb : CountablyGeneratedAC T b)
    (h : letI := hRead.finite a; letI := hRead.finite b
      fairBinaryRisk (D.map a) (D.map b)=fairBinaryRisk a b) (c : ℝ≥0) :
    D.map (c • b⊓a) = c • D.map b⊓D.map a := by
  letI : IsFiniteMeasure (D.map a) := hRead.finite a
  letI : IsFiniteMeasure (D.map b) := hRead.finite b
  letI : IsFiniteMeasure (c • b) := b.smul_finite ENNReal.coe_ne_top
  letI : IsFiniteMeasure (c • b⊓a) := isFiniteMeasure_of_le a inf_le_right
  by_cases hc : c=0
  · subst c
    have h₁ : (0:ℝ≥0) • b⊓a=0 := le_antisymm (inf_le_left.trans_eq (zero_smul ℝ≥0 b)) bot_le
    have h₂ : (0:ℝ≥0) • D.map b⊓D.map a=0 := le_antisymm (inf_le_left.trans_eq (zero_smul ℝ≥0 _)) bot_le
    exact (finiteDecoder_congr (D:=D.map) _ _ h₁).trans (D.zero.trans h₂.symm)
  let k : ℝ≥0 := (1+c)⁻¹
  have hk : 0<k := inv_pos.mpr (by positivity)
  have hkc : (k:ℝ)+(k:ℝ)*(c:ℝ)=1 := by
    change (1+(c:ℝ))⁻¹ + (1+(c:ℝ))⁻¹*(c:ℝ)=1
    field_simp
    <;> ring
  have ht : (k:ℝ)∈Ioo (0:ℝ) 1 := by
    constructor
    · exact_mod_cast hk
    · have : 0 < (k:ℝ)*(c:ℝ) := mul_pos (by exact_mod_cast hk)
        (by exact_mod_cast (pos_iff_ne_zero.mpr hc))
      linarith
  have hL : ENNReal.ofReal (k:ℝ)=(k:ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  have hR : ENNReal.ofReal (1-(k:ℝ))=((k*c:ℝ≥0):ℝ≥0∞) := by
    rw [show 1-(k:ℝ)=((k*c:ℝ≥0):ℝ) by push_cast; linarith]
    exact ENNReal.ofReal_coe_nnreal
  have hs := fairBrierZero_exact_weighted_prior D hRead.imageMass a b ha hb h ht
  change ((ENNReal.ofReal (k:ℝ) • D.map a ⊓ ENNReal.ofReal (1-(k:ℝ)) • D.map b) univ).toReal =
    ((ENNReal.ofReal (k:ℝ) • a ⊓ ENNReal.ofReal (1-(k:ℝ)) • b) univ).toReal at hs
  rw [hL,hR] at hs
  change ((k • D.map a ⊓ (k*c) • D.map b) univ).toReal =
    ((k • a ⊓ (k*c) • b) univ).toReal at hs
  rw [←smul_smul,←smul_smul,←smul_measure_nnreal_inf,←smul_measure_nnreal_inf,inf_comm (D.map a), inf_comm a] at hs
  simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul] at hs
  have htotal : (c • D.map b⊓D.map a) univ=(c • b⊓a) univ := by
    refine (ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top (measure_ne_top (D.map a) _)
      ((inf_le_right : (c • D.map b⊓D.map a)≤D.map a) univ)) (measure_ne_top _ _)).mp ?_
    exact mul_left_cancel₀ (show (k:ℝ)≠0 by exact_mod_cast hk.ne') hs
  letI : IsFiniteMeasure (D.map (c • b⊓a)) := hRead.finite _
  refine Measure.eq_of_le_of_measure_univ_eq ?_ ?_
  · rw [←D.smul]
    apply le_inf
    · exact readout_originalDecoder_mono hRead inf_le_left
    · exact readout_originalDecoder_mono hRead inf_le_right
  · rw [hRead.imageMass _ (ha.mono inf_le_right),htotal]

/-- Exact scale tests transfer each local lower bound, without a common
spatial event decoder on the full host. -/
theorem fairDecoder_local_scaled_order (hRead : ExactProjectionReadout G D)
    (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC T a) (hb : CountablyGeneratedAC T b)
    (h : letI := hRead.finite a; letI := hRead.finite b
      fairBinaryRisk (D.map a) (D.map b)=fairBinaryRisk a b)
    (c : ℝ≥0) {C : Set S} (hC : MeasurableSet C)
    (hOrd : c • (D.map b).restrict C ≤ (D.map a).restrict C) :
    c • b.restrict (readoutCarrier G (a+b) C) ≤ a.restrict (readoutCarrier G (a+b) C) := by
  let I := readoutCarrier G (a+b) C
  have hI : MeasurableSet I := readoutCarrier_measurable _ _
  let v : Measure Ω := c • b
  letI : IsFiniteMeasure v := b.smul_finite ENNReal.coe_ne_top
  letI : IsFiniteMeasure (v⊓a) := isFiniteMeasure_of_le a inf_le_right
  have hv : CountablyGeneratedAC T v := hb.smul _
  have hAc : a≪a+b := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hBc : v≪a+b := by
    intro H hH
    have hz : b H=0 := (Measure.le_add_left le_rfl).absolutelyContinuous hH
    change (c:ℝ≥0∞)*b H=0
    rw [hz,mul_zero]
  have hInf : v⊓a≪a+b := (Measure.absolutelyContinuous_of_le inf_le_right).trans hAc
  have he₁ : D.map ((v⊓a).restrict I) = (D.map (v⊓a)).restrict C := by
    exact (finiteDecoder_congr (D:=D.map) _ _
      (readoutCarrier_projection (Kf:=G) (θ:=a+b) hInf C).symm).trans (hRead.restrict _ hC)
  have he₂ : D.map (v.restrict I) = (D.map v).restrict C := by
    exact (finiteDecoder_congr (D:=D.map) _ _
      (readoutCarrier_projection (Kf:=G) (θ:=a+b) hBc C).symm).trans (hRead.restrict _ hC)
  have hm : (v⊓a).restrict I = v.restrict I := by
    refine Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono subset_rfl inf_le_left) ?_
    rw [←hRead.imageMass _ ((hv.mono inf_le_left).mono Measure.restrict_le_self),
      ←hRead.imageMass _ (hv.mono Measure.restrict_le_self),he₁,he₂]
    have hM := fairDecoder_scaled_meet_for_prior hRead a b ha hb h c
    change D.map (v⊓a) = _ at hM
    rw [hM,finite_measure_restrict_meet _ _ hC,Measure.restrict_smul,inf_eq_left.mpr hOrd]
    change (c • (D.map b).restrict C) univ = ((D.map (c • b)).restrict C) univ
    rw [D.smul,Measure.restrict_smul]
  have : v.restrict I ≤ a.restrict I := hm ▸ Measure.restrict_mono subset_rfl (inf_le_right : v⊓a≤a)
  simpa only [v,Measure.restrict_smul] using this

#print axioms fairDecoder_scaled_meet_for_prior
#print axioms fairDecoder_local_scaled_order
/-- Exact binary Brier equality determines a dominated physical row as the
canonical principal readout lift over the dominating physical row. -/
theorem fairBrierZero_principal_compatibility (hRead : ExactProjectionReadout G D)
    (a b : Measure Ω) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC T a) (hb : CountablyGeneratedAC T b)
    (hab : a≪b)
    (h : letI := hRead.finite a; letI := hRead.finite b
      fairBinaryRisk (D.map a) (D.map b)=fairBinaryRisk a b) :
    a = readout_principalRNSection hRead b (D.map a) := by
  letI : IsFiniteMeasure (D.map a) := hRead.finite a
  letI : IsFiniteMeasure (D.map b) := hRead.finite b
  let f := (D.map a).rnDeriv (D.map b)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have haC : a≪a+b := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hbC : b≪a+b := (Measure.le_add_left le_rfl).absolutelyContinuous
  have hac : D.map a≪D.map b := by
    apply Measure.AbsolutelyContinuous.mk
    intro C hC h₀
    rw [readout_originalDecoder_apply_principal hRead haC hC]
    apply hab
    exact (readout_originalDecoder_apply_principal hRead hbC hC).symm.trans h₀
  letI : IsFiniteMeasure (readout_principalRNSection hRead b (D.map a)) :=
    readout_principalRNSection_finite hRead hac
  apply Eq.symm
  refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.mpr ?_) ?_
  · intro H hH
    change readout_principalDensitySection hRead b f H≤a H
    rw [readout_principalDensitySection_apply hRead b f hH]
    let α := D.map (a.restrict H)
    let β := D.map (b.restrict H)
    have hScale (c : ℝ≥0) {C : Set S} (hC : MeasurableSet C) (hc : ∀ x∈C,(c:ℝ≥0∞)≤f x) :
        (c:ℝ≥0∞)*β C≤α C := by
      have hOrd : c • (D.map b).restrict C≤ (D.map a).restrict C := by
        have hfRep : (D.map b).withDensity f=D.map a := Measure.withDensity_rnDeriv_eq _ _ hac
        rw [←hfRep,restrict_withDensity hC]
        change (c:ℝ≥0∞) • (D.map b).restrict C≤_
        rw [←withDensity_const]
        exact withDensity_mono (ae_restrict_of_forall_mem hC hc)
      let I := readoutCarrier G (a+b) C
      have ho := fairDecoder_local_scaled_order hRead a b ha hb h c hC hOrd
      have hA : a.restrict H≪a+b := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans haC
      have hB : b.restrict H≪a+b := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hbC
      change (c:ℝ≥0∞)*D.map (b.restrict H) C≤D.map (a.restrict H) C
      rw [readout_originalDecoder_apply_principal hRead hA hC,
        readout_originalDecoder_apply_principal hRead hB hC]
      have hI : MeasurableSet I := readoutCarrier_measurable _ _
      rw [Measure.restrict_apply hI,Measure.restrict_apply hI,inter_comm I H]
      simpa only [I,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,Measure.restrict_apply hH] using ho H
    change (∫⁻ x,f x ∂β)≤a H
    rw [lintegral_eq_iSup_eapprox_lintegral hf]
    apply iSup_le
    intro n
    let u := SimpleFunc.eapprox f n
    let A (c : ℝ≥0∞) := u ⁻¹' {c}
    change (∑ c ∈ u.range,c*β (A c))≤a H
    have hA (c : ℝ≥0∞) : MeasurableSet (A c) := u.measurable (measurableSet_singleton c)
    have ht : ∀ c∈u.range,c*β (A c)≤α (A c) := by
      intro c hc
      obtain ⟨x,hx⟩ := SimpleFunc.mem_range.mp hc
      have hFin : c≠⊤ := hx ▸ (SimpleFunc.eapprox_lt_top f n x).ne
      have h := hScale c.toNNReal (hA c) (by
        intro y hy
        rw [ENNReal.coe_toNNReal hFin]
        have hy' : u y=c := hy
        rw [←hy',←SimpleFunc.iSup_eapprox_apply hf y]
        exact le_iSup (fun m=>SimpleFunc.eapprox f m y) n)
      simpa only [ENNReal.coe_toNNReal hFin] using h
    apply (Finset.sum_le_sum ht).trans
    have hD : (↑u.range : Set ℝ≥0∞).PairwiseDisjoint A := by
      intro c hc d hd hcd
      apply Set.disjoint_left.mpr
      intro x hxc hxd
      exact hcd ((show u x=c from hxc).symm.trans (show u x=d from hxd))
    rw [←measure_biUnion_finset hD (fun c _=>hA c)]
    calc
      _ ≤ α univ := measure_mono (subset_univ _)
      _ = (a.restrict H) univ := hRead.imageMass _ (ha.mono Measure.restrict_le_self)
      _ = a H := Measure.restrict_apply_univ _
  · exact (readout_principalRNSection_mass hRead hac).trans (hRead.imageMass a ha)

#print axioms fairBrierZero_principal_compatibility

theorem fairReadout_restricted_principalRN (hRead : ExactProjectionReadout G D)
    {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hab : a≪b) (he : a=readout_principalRNSection hRead b (D.map a))
    {H : Set Ω} (hH : MeasurableSet H) :
    D.map (a.restrict H)=(D.map (b.restrict H)).withDensity ((D.map a).rnDeriv (D.map b)) := by
  let f := (D.map a).rnDeriv (D.map b)
  ext C hC
  let I := readoutCarrier G b C
  have hI : MeasurableSet I := readoutCarrier_measurable _ _
  have hA : a.restrict H≪b := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans hab
  rw [readout_originalDecoder_apply_principal hRead hA hC,Measure.restrict_apply hI,
    withDensity_apply _ hC]
  change a (I∩H)=∫⁻ x,f x ∂((D.map (b.restrict H)).restrict C)
  conv_lhs => rw [he,readout_principalRNSection,readout_principalDensitySection_apply hRead b f (hI.inter hH)]
  have hR : (D.map (b.restrict H)).restrict C=D.map (b.restrict (I∩H)) := by
    rw [←hRead.restrict _ hC]
    apply finiteDecoder_congr (D:=D.map)
    rw [readoutCarrier_projection (Kf:=G) (θ:=b)
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) C,Measure.restrict_restrict hI,inter_comm]
  rw [hR]

theorem fairReadout_principalRN_trans (hRead : ExactProjectionReadout G D)
    {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b] {u : Measure S} [IsFiniteMeasure u]
    (hab : a≪b) (he : a=readout_principalRNSection hRead b (D.map a))
    (hu : u≪D.map a) :
    readout_principalRNSection hRead a u=readout_principalRNSection hRead b u := by
  letI : IsFiniteMeasure (D.map a) := hRead.finite a
  letI : IsFiniteMeasure (D.map b) := hRead.finite b
  let f := (D.map a).rnDeriv (D.map b)
  let g := u.rnDeriv (D.map a)
  let k := u.rnDeriv (D.map b)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hfg : g*f=ᵐ[D.map b] k := Measure.rnDeriv_mul_rnDeriv hu
  ext H hH
  simp only [readout_principalRNSection,readout_principalDensitySection_apply hRead _ _ hH]
  rw [fairReadout_restricted_principalRN hRead hab he hH,lintegral_withDensity_eq_lintegral_mul _ hf hg]
  apply lintegral_congr_ae
  have hLe := readout_originalDecoder_mono hRead
    (Measure.restrict_le_self (μ:=b) (s:=H))
  exact hLe.absolutelyContinuous.ae_le (hfg.mono (fun x hx=>by
    change g x*f x=k x at hx
    change f x*g x=k x
    rw [mul_comm]
    exact hx))

section FairDominatingNominal
universe ub
variable {B : Type ub} [MeasurableSpace B] {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]

/-- Any finite source-band input has a dominating actual full nominal row,
even with no separability of the whole band. -/
theorem fair_exists_dominating_nominal (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
    ∃ i,u≪P i := by
  let j : Y := Classical.choice inferInstance
  let r := u+P j
  let m := r.map p
  letI : IsFiniteMeasure m := Measure.isFiniteMeasure_map _ _
  have hr : CountablyGeneratedAC P r := hu.add (CountablyGeneratedAC.generator P j)
  have hm₁ : m≪μ := generatedAC_map_dominated hr hp hP
  have hm₂ : μ≪m := (hP j) ▸ (Measure.absolutelyContinuous_of_le
    (show P j≤r from Measure.le_add_left le_rfl)).map hp
  let v := baseDensityRow p m r μ
  letI : IsFiniteMeasure v := baseDensityRow_finite hp rfl hm₂
  have hv := hr.trans_ac (baseDensityRow_AC p m r μ)
  have hrV : r≪v := by
    let d := μ.rnDeriv m ∘ p
    have hd : Measurable d := (Measure.measurable_rnDeriv μ m).comp hp
    have hd₀ : ∀ᵐ x ∂r,d x≠0 := by
      exact ae_of_ae_map (μ:=r) (p:=fun x=>μ.rnDeriv m x≠0) hp.aemeasurable
        ((Measure.rnDeriv_pos' hm₁).mono (fun x hx=>hx.ne'))
    intro A h₀
    change r.withDensity d A=0 at h₀
    have h₁ := (withDensity_apply_eq_zero (μ:=r) (s:=A) hd).mp h₀
    have hEq : ({x | d x≠0}∩A : Set S) =ᵐ[r] A := hd₀.mono
      (by intro x hx; apply propext; change (d x≠0 ∧ x∈A) ↔ x∈A; exact ⟨And.right,fun h=>⟨hx,h⟩⟩)
    exact (measure_congr hEq).symm.trans h₁
  obtain ⟨i,hi⟩ := hFull v hv (baseDensityRow_map hp rfl hm₂)
  exact ⟨i, hi.symm ▸ (Measure.absolutelyContinuous_of_le
    (show u≤r from Measure.le_add_right le_rfl)).trans hrV⟩

#print axioms fairReadout_principalRN_trans
#print axioms fair_exists_dominating_nominal
end FairDominatingNominal

section FairZeroCoherentNominalRows
universe ub
variable {B : Type ub} [MeasurableSpace B] {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
variable (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable (hRead : ExactProjectionReadout G D) (hRow : ∀ i,D.map (T i)=P i)
variable (hGain : ∀ i j,fairBinaryRisk (P i) (P j)=fairBinaryRisk (T i) (T j))

include hp hP hFull in
theorem fairNominalPairCommonBound (i j : Y) :
    ∃ k : Y,(1/2:ℝ≥0) • P i≤P k ∧ (1/2:ℝ≥0) • P j≤P k := by
  let c : ℝ≥0 := 1/2
  let r : Measure S := c • (P i+P j)
  letI : IsFiniteMeasure r := (P i+P j).smul_finite ENNReal.coe_ne_top
  have hr : CountablyGeneratedAC P r :=
    ((CountablyGeneratedAC.generator P i).add (CountablyGeneratedAC.generator P j)).smul _
  have hs : r.map p=μ := by
    change ((c:ℝ≥0∞) • (P i+P j)).map p=_
    rw [Measure.map_smul _ hp.aemeasurable,Measure.map_add _ _ hp,hP i,hP j]
    ext A hA
    simp only [Measure.smul_apply,smul_eq_mul,Measure.add_apply]
    have h : (c:ℝ≥0∞)+(c:ℝ≥0∞)=1 := by
      rw [←ENNReal.coe_add,show c+c=1 by norm_num [c],ENNReal.coe_one]
    rw [mul_add,←add_mul,h,one_mul]
  obtain ⟨k,hk⟩ := hFull r hr hs
  have hmono (v w : Measure S) (h : v≤w) : c • v≤c • w := fun A=>by
    change (c:ℝ≥0∞)*v A≤(c:ℝ≥0∞)*w A
    exact mul_le_mul_right (h A) _
  exact ⟨k,hk.symm ▸ hmono _ _ (Measure.le_add_right le_rfl),
    hk.symm ▸ hmono _ _ (Measure.le_add_left le_rfl)⟩

include hRead hRow hGain in
theorem fairZero_nominal_host_dominance {i k : Y} {c : ℝ≥0} (hc : c≠0)
    (hi : c • P i≤P k) : T i≪T k := by
  have hEq : letI := hRead.finite (T k); letI := hRead.finite (T i)
      fairBinaryRisk (D.map (T k)) (D.map (T i))=fairBinaryRisk (T k) (T i) := by
    letI : IsFiniteMeasure (D.map (T k)) := hRead.finite _
    letI : IsFiniteMeasure (D.map (T i)) := hRead.finite _
    exact (fairBinaryRisk_congr_pair (hRow k) (hRow i)).trans (hGain k i)
  have hM := fairDecoder_scaled_meet_for_prior hRead (T k) (T i)
    (CountablyGeneratedAC.generator _ _) (CountablyGeneratedAC.generator _ _) hEq c
  let w := c • T i ⊓ T k
  letI : IsFiniteMeasure w := isFiniteMeasure_of_le (T k) inf_le_right
  letI : IsFiniteMeasure (c • T i) := (T i).smul_finite ENNReal.coe_ne_top
  have hw : CountablyGeneratedAC T w :=
    ((CountablyGeneratedAC.generator T i).smul (c:ℝ≥0∞)).mono inf_le_left
  have he : w=c • T i := by
    refine Measure.eq_of_le_of_measure_univ_eq inf_le_left ?_
    rw [←hRead.imageMass w hw,←hRead.imageMass (c • T i) ((CountablyGeneratedAC.generator T i).smul _)]
    change D.map w=_ at hM
    rw [hM,D.smul,hRow i,hRow k,inf_eq_left.mpr hi]
  have hL : c • T i≤T k := he ▸ (inf_le_right : w≤T k)
  have hc' : (c:ℝ≥0∞)≠0 := by exact_mod_cast hc
  exact ((Measure.AbsolutelyContinuous.refl (T i)).smul_right hc').trans hL.absolutelyContinuous

include hRead hRow hGain hp hP hFull in
theorem fairZero_nominal_principal_independent (u : Measure S) [IsFiniteMeasure u]
    {i j : Y} (hi : u≪P i) (hj : u≪P j) :
    readout_principalRNSection hRead (T i) u=readout_principalRNSection hRead (T j) u := by
  obtain ⟨k,hik,hjk⟩ := fairNominalPairCommonBound hp hP hFull i j
  have hLift (r : Y) (hr : (1/2:ℝ≥0) • P r≤P k) (hAC : u≪P r) :
      readout_principalRNSection hRead (T r) u=readout_principalRNSection hRead (T k) u := by
    have hac := fairZero_nominal_host_dominance hRead hRow hGain (by norm_num : (1/2:ℝ≥0)≠0) hr
    have hEq : letI := hRead.finite (T r); letI := hRead.finite (T k)
        fairBinaryRisk (D.map (T r)) (D.map (T k))=fairBinaryRisk (T r) (T k) := by
      letI : IsFiniteMeasure (D.map (T r)) := hRead.finite _
      letI : IsFiniteMeasure (D.map (T k)) := hRead.finite _
      exact (fairBinaryRisk_congr_pair (hRow r) (hRow k)).trans (hGain r k)
    exact fairReadout_principalRN_trans hRead hac (fairBrierZero_principal_compatibility hRead (T r) (T k)
      (CountablyGeneratedAC.generator _ _) (CountablyGeneratedAC.generator _ _) hac hEq) ((hRow r).symm ▸ hAC)
  exact (hLift i hik hi).trans (hLift j hjk hj).symm

#print axioms fairZero_nominal_principal_independent
end FairZeroCoherentNominalRows

section FairDerivedAssembly
universe ub
variable {B : Type ub} [MeasurableSpace B] {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
variable (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)
variable (hRead : ExactProjectionReadout G D) (hRow : ∀ i,D.map (T i)=P i)
variable (hGain : ∀ i j,fairBinaryRisk (P i) (P j)=fairBinaryRisk (T i) (T j))

noncomputable def fairDominatingNominalIndex
    (u : Measure S) [IsFiniteMeasure u] : Y :=
  Classical.choose (fair_exists_dominating_nominal hp hP hFull
    (finiteBandPart P u) (finiteBandPart_mem _ _))

theorem fairDominatingNominalIndex_spec (u : Measure S) [IsFiniteMeasure u] :
    finiteBandPart P u≪P (fairDominatingNominalIndex hp hP hFull u) :=
  Classical.choose_spec (fair_exists_dominating_nominal hp hP hFull
    (finiteBandPart P u) (finiteBandPart_mem _ _))

noncomputable def fairZeroRecoveredMap (u : Measure S) [IsFiniteMeasure u] : Measure Ω :=
  readout_principalRNSection hRead (T (fairDominatingNominalIndex hp hP hFull u)) (finiteBandPart P u)

include hRow hGain in
theorem fairZeroRecoveredMap_identifies (u : Measure S) [IsFiniteMeasure u] {i : Y}
    (hi : finiteBandPart P u≪P i) :
    fairZeroRecoveredMap hp hP hFull hRead u=readout_principalRNSection hRead (T i) (finiteBandPart P u) :=
  fairZero_nominal_principal_independent hp hP hFull hRead hRow hGain _
    (fairDominatingNominalIndex_spec hp hP hFull u) hi

include hRow hGain in
theorem fairZeroRecoveredMap_generated (u : Measure S) [IsFiniteMeasure u] {i : Y}
    (hu : CountablyGeneratedAC P u) (hi : u≪P i) :
    fairZeroRecoveredMap hp hP hFull hRead u=readout_principalRNSection hRead (T i) u := by
  have he := finiteBandPart_eq_self_of_generated u hu
  have hv : finiteBandPart P u ≪ P i := he.symm ▸ hi
  exact (fairZeroRecoveredMap_identifies hp hP hFull hRead hRow hGain u hv).trans
    (congrArg (readout_principalRNSection hRead (T i)) he)

include hRow hGain in
noncomputable def fairZeroRecoveredArrow : PositiveBandArrow P T where
  map := fairZeroRecoveredMap hp hP hFull hRead
  finite u _ _ := readout_principalRNSection_finite hRead
    ((hRow (fairDominatingNominalIndex hp hP hFull u)).symm ▸ fairDominatingNominalIndex_spec hp hP hFull u)
  mem u _ _ := (CountablyGeneratedAC.generator T _).trans_ac
    (readout_principalRNSection_AC hRead _ _)
  add u v _ _ := by
    obtain ⟨i,hi⟩ := fair_exists_dominating_nominal hp hP hFull
      (finiteBandPart P (u+v)) (finiteBandPart_mem _ _)
    rw [finiteBandPart_add] at hi
    have hu := (Measure.absolutelyContinuous_of_le (show finiteBandPart P u≤finiteBandPart P u+finiteBandPart P v
      from Measure.le_add_right le_rfl)).trans hi
    have hv := (Measure.absolutelyContinuous_of_le (show finiteBandPart P v≤finiteBandPart P u+finiteBandPart P v
      from Measure.le_add_left le_rfl)).trans hi
    rw [fairZeroRecoveredMap_identifies hp hP hFull hRead hRow hGain (u+v) (by rwa [finiteBandPart_add]),
      fairZeroRecoveredMap_identifies hp hP hFull hRead hRow hGain u hu,
      fairZeroRecoveredMap_identifies hp hP hFull hRead hRow hGain v hv,
      finiteBandPart_add,readout_principalRNSection_add]
  smul c u _ := by
    obtain ⟨i,hi⟩ := fair_exists_dominating_nominal hp hP hFull (finiteBandPart P u) (finiteBandPart_mem _ _)
    have hc : finiteBandPart P (c • u)≪P i := by
      rw [finiteBandPart_smul_nnreal]
      intro A hA
      change (c:ℝ≥0∞)*finiteBandPart P u A=0
      rw [hi hA,mul_zero]
    rw [fairZeroRecoveredMap_identifies hp hP hFull hRead hRow hGain (c • u) hc,
      fairZeroRecoveredMap_identifies hp hP hFull hRead hRow hGain u hi,
      finiteBandPart_smul_nnreal,readout_principalRNSection_smul]

theorem fairZeroRecoveredArrow_recovers
    (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
    let F := fairZeroRecoveredArrow hp hP hFull hRead hRow hGain
    letI := F.finite u hu
    D.map (F.map u)=u := by
  let F := fairZeroRecoveredArrow hp hP hFull hRead hRow hGain
  letI := F.finite u hu
  let i := fairDominatingNominalIndex hp hP hFull u
  have hi : finiteBandPart P u≪D.map (T i) :=
    (hRow i).symm ▸ fairDominatingNominalIndex_spec hp hP hFull u
  letI : IsFiniteMeasure (readout_principalRNSection hRead (T i) (finiteBandPart P u)) :=
    readout_principalRNSection_finite hRead hi
  change D.map (readout_principalRNSection hRead (T i) (finiteBandPart P u)) = u
  exact (readout_principalRNSection_recovers hRead hi).trans (finiteBandPart_eq_self_of_generated u hu)

theorem fairZeroRecoveredArrow_mass
    (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
    (fairZeroRecoveredArrow hp hP hFull hRead hRow hGain).map u univ=u univ := by
  let F := fairZeroRecoveredArrow hp hP hFull hRead hRow hGain
  letI := F.finite u hu
  exact (hRead.imageMass _ (F.mem u hu)).symm.trans
    (congrArg (fun ρ : Measure S=>ρ univ) (fairZeroRecoveredArrow_recovers hp hP hFull hRead hRow hGain u hu))

theorem fairZeroRecoveredArrow_row (i : Y) :
    (fairZeroRecoveredArrow hp hP hFull hRead hRow hGain).map (P i)=T i := by
  let F := fairZeroRecoveredArrow hp hP hFull hRead hRow hGain
  change fairZeroRecoveredMap hp hP hFull hRead (P i)=T i
  rw [fairZeroRecoveredMap_generated hp hP hFull hRead hRow hGain _ (CountablyGeneratedAC.generator P i) .rfl]
  calc
    _ = readout_principalRNSection hRead (T i) (D.map (T i)) :=
      congrArg _ (hRow i).symm
    _ = _ := (fairBrierZero_principal_compatibility hRead (T i) (T i)
      (CountablyGeneratedAC.generator _ _) (CountablyGeneratedAC.generator _ _) .rfl (by
        letI : IsFiniteMeasure (D.map (T i)) := hRead.finite _
        exact (fairBinaryRisk_congr_pair (hRow i) (hRow i)).trans (hGain i i))).symm

#print axioms fairZeroRecoveredArrow_recovers
#print axioms fairZeroRecoveredArrow_mass
#print axioms fairZeroRecoveredArrow_row
theorem fairReadout_principalRN_mono (hRead : ExactProjectionReadout G D)
    (θ : Measure Ω) [IsFiniteMeasure θ] {u v : Measure S} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (h : u≤v) : readout_principalRNSection hRead θ u≤readout_principalRNSection hRead θ v := by
  have he := readout_principalRNSection_add hRead θ (v-u) u
  rw [Measure.sub_add_cancel_of_le h] at he
  exact (Measure.le_add_left le_rfl).trans_eq he.symm

theorem fairReadout_principalRN_inf (hRead : ExactProjectionReadout G D)
    {θ : Measure Ω} [IsFiniteMeasure θ] (hθ : CountablyGeneratedAC T θ)
    {u v : Measure S} [IsFiniteMeasure u] [IsFiniteMeasure v] (hu : u≪D.map θ) (hv : v≪D.map θ) :
    readout_principalRNSection hRead θ (u⊓v)=
      readout_principalRNSection hRead θ u⊓readout_principalRNSection hRead θ v := by
  let J := readout_principalRNSection hRead θ
  let w := J u⊓J v
  have hu' : u⊓v≪D.map θ := (Measure.absolutelyContinuous_of_le inf_le_left).trans hu
  letI : IsFiniteMeasure (u⊓v) := isFiniteMeasure_of_le u inf_le_left
  letI : IsFiniteMeasure (J u) := readout_principalRNSection_finite hRead hu
  letI : IsFiniteMeasure (J v) := readout_principalRNSection_finite hRead hv
  letI : IsFiniteMeasure (J (u⊓v)) := readout_principalRNSection_finite hRead hu'
  letI : IsFiniteMeasure w := isFiniteMeasure_of_le (J u) inf_le_left
  have hw : w≪θ := (Measure.absolutelyContinuous_of_le inf_le_left).trans
    (readout_principalRNSection_AC hRead θ u)
  have h₁ : D.map w ≤ u := (readout_originalDecoder_mono hRead (inf_le_left : w≤J u)).trans_eq
    (readout_principalRNSection_recovers hRead hu)
  have h₂ : D.map w ≤ v := (readout_originalDecoder_mono hRead (inf_le_right : w≤J v)).trans_eq
    (readout_principalRNSection_recovers hRead hv)
  have hJW : J (u⊓v)≤w :=
    le_inf (fairReadout_principalRN_mono hRead θ inf_le_left) (fairReadout_principalRN_mono hRead θ inf_le_right)
  refine Measure.eq_of_le_of_measure_univ_eq hJW ?_
  rw [readout_principalRNSection_mass hRead hu',←hRead.imageMass w (hθ.trans_ac hw)]
  exact le_antisymm ((le_trans (readout_principalRNSection_recovers hRead hu').ge
    (readout_originalDecoder_mono hRead hJW)) univ) ((le_inf h₁ h₂) univ)

theorem fairZeroRecoveredArrow_inf
    (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v) :
    let F := fairZeroRecoveredArrow hp hP hFull hRead hRow hGain
    F.map (u⊓v)=F.map u⊓F.map v := by
  obtain ⟨i,hi⟩ := fair_exists_dominating_nominal hp hP hFull (u+v) (hu.add hv)
  have hui := (Measure.absolutelyContinuous_of_le (Measure.le_add_right (le_rfl : u≤u))).trans hi
  have hvi := (Measure.absolutelyContinuous_of_le (Measure.le_add_left (le_rfl : v≤v))).trans hi
  have hwi := (Measure.absolutelyContinuous_of_le (inf_le_left : u⊓v≤u)).trans hui
  change fairZeroRecoveredMap hp hP hFull hRead (u⊓v)=
    fairZeroRecoveredMap hp hP hFull hRead u⊓fairZeroRecoveredMap hp hP hFull hRead v
  rw [fairZeroRecoveredMap_generated hp hP hFull hRead hRow hGain _ (hu.mono inf_le_left) hwi,
    fairZeroRecoveredMap_generated hp hP hFull hRead hRow hGain _ hu hui,
    fairZeroRecoveredMap_generated hp hP hFull hRead hRow hGain _ hv hvi]
  exact fairReadout_principalRN_inf hRead (CountablyGeneratedAC.generator _ _) ((hRow i).symm ▸ hui)
    ((hRow i).symm ▸ hvi)

theorem fairZeroRecoveredArrow_singular
    (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v) (hs : u⟂ₘv) :
    let F := fairZeroRecoveredArrow hp hP hFull hRead hRow hGain
    F.map u ⟂ₘ F.map v := by
  let F := fairZeroRecoveredArrow hp hP hFull hRead hRow hGain
  apply Measure.mutuallySingular_iff_disjoint.mpr
  apply disjoint_iff.mpr
  change F.map u⊓F.map v=0
  rw [←fairZeroRecoveredArrow_inf hp hP hFull hRead hRow hGain u v hu hv]
  have he : u⊓v=0 := (Measure.mutuallySingular_iff_disjoint.mp hs).eq_bot
  exact (finiteDecoder_congr (D:=F.map) _ _ he).trans F.zero

theorem fairZeroRecoveredArrow_signed :
    let F := fairZeroRecoveredArrow hp hP hFull hRead hRow hGain
    (∀ s,D.toSignedLinear (F.toSignedLinear s)=s) ∧
    (∀ s, (F.toSignedLinear s).1.totalVariation univ=s.1.totalVariation univ) ∧
    (∀ s,(F.toSignedLinear s).1.toJordanDecomposition.posPart=F.map s.1.toJordanDecomposition.posPart ∧
      (F.toSignedLinear s).1.toJordanDecomposition.negPart=F.map s.1.toJordanDecomposition.negPart) ∧
    ∀ i,(F.toSignedLinear ⟨(P i).toSignedMeasure,signed_toSignedMeasure_mem P _ (CountablyGeneratedAC.generator P i)⟩).1 =
      (T i).toSignedMeasure := by
  let F := fairZeroRecoveredArrow hp hP hFull hRead hRow hGain
  have hd := fairZeroRecoveredArrow_singular hp hP hFull hRead hRow hGain
  have hm := fairZeroRecoveredArrow_mass hp hP hFull hRead hRow hGain
  refine ⟨F.signedVal_recover D (fairZeroRecoveredArrow_recovers hp hP hFull hRead hRow hGain),
    F.signedVal_totalVariation hd hm,F.signedVal_Jordan hd,?_⟩
  intro i
  change F.signedVal _ = _
  let hi := CountablyGeneratedAC.generator P i
  letI := F.finite (P i) hi
  rw [F.signedVal_positive _ hi]
  exact finite_signed_conversion_congr (fairZeroRecoveredArrow_row hp hP hFull hRead hRow hGain i)

#print axioms fairZeroRecoveredArrow_signed

end FairDerivedAssembly

end FairZeroScaledReadout


section FairCoinZeroActual
universe us uo uy ub
variable {S : Type us} {Ω : Type uo} {Y : Type uy} {B : Type ub}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
open InvariantsAndUniversality.StatisticalExperiments
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

structure FairExactSameAmbientSection (D : PositiveBandArrow T P) (F : PositiveBandArrow P T) : Prop where
  recover : ∀ s,D.toSignedLinear (F.toSignedLinear s)=s
  variation : ∀ s,(F.toSignedLinear s).1.totalVariation univ=s.1.totalVariation univ
  jordan : ∀ s,(F.toSignedLinear s).1.toJordanDecomposition.posPart=F.map s.1.toJordanDecomposition.posPart ∧
    (F.toSignedLinear s).1.toJordanDecomposition.negPart=F.map s.1.toJordanDecomposition.negPart
  row : ∀ i,F.map (P i)=T i

theorem fairCoin_zero_unmarked_actual (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ=0) (hM : ∀ y,T y univ=P y univ)
    (hT : ∀ y j,overlapDistance (T y) (T j)=overlapDistance (P y) (P j))
    (hGain : ∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j)≤0) :
    ∃ (D : PositiveBandArrow T P) (F : PositiveBandArrow P T),
      OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map ∧
      FairExactSameAmbientSection D F := by
  obtain ⟨D,A,E,hD,_,hA,_,_,_,_⟩ :=
    metricDecodingUnmarked.{us,uo,ub,uy,uy,uy} P T hp μ hP hFull hR h₂ hM hT
  let G := eventBandReadoutFamily (measurablePullbackBase hp) P T
  letI : ∀ C r,IsFiniteMeasure (G C r) := fun C r=>by
    change IsFiniteMeasure (recoveredBandProjection (cutChanges P T r.patch) (T r.row))
    rw [recoveredBandProjection_eq]
    infer_instance
  have hRead : ExactProjectionReadout G D := by
    refine ⟨?_,?_,originalDecoder_isFiniteMeasure hD,hD.imageMass⟩
    · intro a _ C hC
      simpa only [recoveredBandProjection_eq] using hD.readout a hC
    · intro a _ C hC
      have h := hD.restrict a hC
      change D.map (recoveredBandProjection _ a) = _ at h
      exact (finiteDecoder_congr (D:=D.map) _ _ (recoveredBandProjection_eq _ a).symm).trans h
  have hGain' (i j : Y) : fairBinaryRisk (P i) (P j)=fairBinaryRisk (T i) (T j) := by
    letI : IsFiniteMeasure (D.map (T i)) := hRead.finite _
    letI : IsFiniteMeasure (D.map (T j)) := hRead.finite _
    have h := fairBinaryRisk_positiveArrow_mono D hRead.imageMass
      (CountablyGeneratedAC.generator T i) (CountablyGeneratedAC.generator T j)
    have he := fairBinaryRisk_congr_pair (hD.recover i) (hD.recover j)
    exact le_antisymm (sub_nonpos.mp (hGain i j)) (h.trans_eq he)
  let F := fairZeroRecoveredArrow hp hP hFull hRead hD.recover hGain'
  obtain ⟨hL,hV,hJ,_⟩ := fairZeroRecoveredArrow_signed hp hP hFull hRead hD.recover hGain'
  exact ⟨D,F,hD,hL,hV,hJ,fairZeroRecoveredArrow_row hp hP hFull hRead hD.recover hGain'⟩

theorem fairCoin_zero_marked_actual (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hQ : ∀ y,(T y).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hMarked : MarkedBasePasting P T p q)
    (hT : ∀ y j,overlapDistance (T y) (T j)=overlapDistance (P y) (P j))
    (hGain : ∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j)≤0) :
    ∃ (D : MarkedBandPositiveDecoder P T p q) (F : PositiveBandArrow P T),
      FairExactSameAmbientSection D.toArrow F ∧ SignedBandMapBase F.toSignedLinear p q := by
  obtain ⟨D,A,E,y₀,hD,hE,_,hA,hSD,_,_,_,_⟩ :=
    metricDecodingMarked.{us,uo,ub,uy,uy,uy} P T hp hq μ hP hQ hFull hMarked hT
  have hRead := marked_projection_readout hp hq D hA
  have hGain' (i j : Y) : fairBinaryRisk (P i) (P j)=fairBinaryRisk (T i) (T j) := by
    letI : IsFiniteMeasure (D.toArrow.map (T i)) := hRead.finite _
    letI : IsFiniteMeasure (D.toArrow.map (T j)) := hRead.finite _
    have h := fairBinaryRisk_positiveArrow_mono D.toArrow hRead.imageMass
      (CountablyGeneratedAC.generator T i) (CountablyGeneratedAC.generator T j)
    have he := fairBinaryRisk_congr_pair (hD.row i) (hD.row j)
    exact le_antisymm (sub_nonpos.mp (hGain i j)) (h.trans_eq he)
  let F := fairZeroRecoveredArrow hp hP hFull hRead hD.row hGain'
  obtain ⟨hL,hV,hJ,_⟩ := fairZeroRecoveredArrow_signed hp hP hFull hRead hD.row hGain'
  refine ⟨D,F,⟨hL,hV,hJ,fairZeroRecoveredArrow_row hp hP hFull hRead hD.row hGain'⟩,?_⟩
  intro s C hC
  have h := hSD.base (F.toSignedLinear s) C hC
  rw [hL s] at h
  exact h.symm

#print axioms fairCoin_zero_unmarked_actual
#print axioms fairCoin_zero_marked_actual
end FairCoinZeroActual

section QuadraticRankAllocation
variable {X : Type*} [MeasurableSpace X]

def quadraticAllocationSet (μ : Measure X) (r : X→ℝ) (ε : ℝ) : Set ℝ :=
  {z | ∃ d : X→ℝ, Measurable d ∧ (∀ x,d x∈Icc (0:ℝ) 1) ∧
    (∫ x,d x^2 ∂μ)≤ε ∧ ∫ x,min 1 (r x*d x) ∂μ=z}

def quadraticRankAllocation (μ : Measure X) (r : X→ℝ) (ε : ℝ) : ℝ :=
  sSup (quadraticAllocationSet μ r ε)

theorem zero_mem_quadraticAllocationSet (μ : Measure X) (r : X→ℝ) {ε : ℝ} (hε : 0≤ε) :
    0∈quadraticAllocationSet μ r ε := by
  refine ⟨fun _=>0,measurable_const,(fun _=>⟨le_rfl,zero_le_one⟩),?_,?_⟩
  · simpa using hε
  · simp

theorem quadraticAllocationSet_upper (μ : Measure X) [IsFiniteMeasure μ]
    (r : X→ℝ) (hr : Measurable r) (hP : ∀ x,0≤r x) (ε : ℝ) :
    BddAbove (quadraticAllocationSet μ r ε) := by
  refine ⟨(μ univ).toReal,?_⟩
  rintro z ⟨d,hd,hD,_,rfl⟩
  have hI : Integrable (fun x=>min 1 (r x*d x)) μ :=
    threshold_real_bounded_integrable _ (measurable_const.min (hr.mul hd))
      (fun x=>⟨le_min zero_le_one (mul_nonneg (hP x) (hD x).1),min_le_left _ _⟩)
  have h := integral_mono hI (integrable_const 1) (fun x=> min_le_left _ _)
  simpa [measureReal_def] using h

theorem quadraticRankAllocation_bound (μ : Measure X) [IsFiniteMeasure μ]
    (hm : (μ univ).toReal≤1) (r : X→ℝ) (hr : Measurable r) (hP : ∀ x,0≤r x)
    (ε M : ℝ) (hε : 0≤ε) (hM : 0≤M) :
    quadraticRankAllocation μ r ε≤M*Real.sqrt ε+(μ {x|M<r x}).toReal := by
  apply csSup_le ⟨0,zero_mem_quadraticAllocationSet μ r hε⟩
  rintro z ⟨d,hd,hD,hBudget,rfl⟩
  have hI : Integrable (fun x=>min 1 (r x*d x)) μ :=
    threshold_real_bounded_integrable _ (measurable_const.min (hr.mul hd))
      (fun x=>⟨le_min zero_le_one (mul_nonneg (hP x) (hD x).1),min_le_left _ _⟩)
  have hId : Integrable d μ := threshold_real_bounded_integrable _ hd hD
  have hS (x : X) : d x^2∈Icc (0:ℝ) 1 := ⟨sq_nonneg _,by
    nlinarith [mul_nonneg (hD x).1 (sub_nonneg.mpr (hD x).2)]⟩
  have hI' : Integrable (fun x=>d x^2) μ :=
    threshold_real_bounded_integrable _ (hd.pow_const _) hS
  have hCS := squared_integral_abs_le_mass μ hId hI'
  have hAbs : (∫ x,|d x| ∂μ)=∫ x,d x ∂μ :=
    integral_congr_ae (ae_of_all _ fun x=>abs_of_nonneg (hD x).1)
  rw [hAbs] at hCS
  have h_sq : (∫ x,d x ∂μ)^2≤ε := hCS.trans ((mul_le_of_le_one_left
    (integral_nonneg (fun _=>sq_nonneg _)) hm).trans hBudget)
  have hInt : (∫ x,d x ∂μ)≤Real.sqrt ε := by
    have hPos := Real.sqrt_nonneg ε
    have hEq := Real.sq_sqrt hε
    nlinarith [integral_nonneg (μ:=μ) fun x=>(hD x).1]
  let W := {x | M<r x}
  have hW : MeasurableSet W := measurableSet_lt measurable_const hr
  have hu : Integrable (W.indicator (fun _=> (1:ℝ))) μ := (integrable_const _).indicator hW
  have h := integral_mono hI ((hId.const_mul M).add hu)
    (fun x=>by
      change min 1 (r x*d x) ≤ M*d x+W.indicator (fun _=> (1:ℝ)) x
      by_cases hx : x∈W
      · have he : 0≤M*d x := mul_nonneg hM (hD x).1
        exact (min_le_left _ _).trans (by simp [Set.indicator_of_mem hx,he])
      · simp only [Set.indicator_of_notMem hx,add_zero]
        exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (le_of_not_gt hx) (hD x).1))
  change (∫ x,min 1 (r x*d x) ∂μ)≤∫ x,M*d x+W.indicator (fun _=> (1:ℝ)) x ∂μ at h
  rw [integral_add (hId.const_mul M) hu,integral_const_mul,
    integral_indicator hW,integral_const,measureReal_def,Measure.restrict_apply_univ,
    smul_eq_mul,mul_one] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hInt hM) le_rfl)

theorem quadratic_tail_vanishes (μ : Measure X) [IsFiniteMeasure μ]
    {r : X→ℝ} (hr : Measurable r) :
    Tendsto (fun n : ℕ=>(μ {x | (n:ℝ)<r x}).toReal) atTop (𝓝 0) := by
  let A (n : ℕ) := {x | (n:ℝ)<r x}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const hr
  have hAnti : Antitone A := by
    intro i j hij x hx
    change (j:ℝ)<r x at hx
    change (i:ℝ)<r x
    exact lt_of_le_of_lt (by exact_mod_cast hij) hx
  have hEmpty : (⋂ n,A n)=∅ := by
    ext x
    simp only [mem_iInter,notMem_empty,iff_false]
    intro h
    obtain ⟨n,hn⟩ := exists_nat_gt (r x)
    exact (not_lt_of_ge hn.le) (h n)
  have h := tendsto_measure_iInter_atTop (μ:=μ) (fun i=>(hA i).nullMeasurableSet)
    hAnti ⟨0,measure_ne_top _ _⟩
  rw [hEmpty,measure_empty] at h
  have ht : Tendsto (fun n : ℕ=> μ (A n)) atTop (𝓝 (0:ℝ≥0∞)) := h
  have h' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  simpa only [Function.comp_def, ENNReal.toReal_zero,A] using h'

theorem quadraticRankAllocation_tendsto_zero (μ : Measure X) [IsFiniteMeasure μ]
    (hm : (μ univ).toReal≤1) (r : X→ℝ) (hr : Measurable r) (hP : ∀ x,0≤r x) :
    Tendsto (quadraticRankAllocation μ r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hLower : 0≤quadraticRankAllocation μ r ε :=
      le_csSup (quadraticAllocationSet_upper μ r hr hP ε)
        (zero_mem_quadraticAllocationSet μ r (show 0<ε from hε).le)
    exact ha.trans_le hLower
  · intro b hb
    obtain ⟨n,hn⟩ := ((tendsto_order.mp (quadratic_tail_vanishes μ hr)).2 (b/2) (by linarith)).exists
    have hlim : Tendsto (fun ε : ℝ=>(n:ℝ)*Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ=>(n:ℝ)*Real.sqrt ε) := continuous_const.mul Real.continuous_sqrt
      have ht : Tendsto (fun ε : ℝ=>(n:ℝ)*Real.sqrt ε) (𝓝[>] (0:ℝ))
          (𝓝 ((n:ℝ)*Real.sqrt (0:ℝ))) := hc.continuousAt.continuousWithinAt
      simpa only [Real.sqrt_zero,mul_zero] using ht
    filter_upwards [(tendsto_order.mp hlim).2 (b/2) (by linarith),self_mem_nhdsWithin]
      with ε hε hE
    have h := quadraticRankAllocation_bound μ hm r hr hP ε n (show 0<ε from hE).le (by positivity)
    exact h.trans_lt (by linarith)

#print axioms quadraticRankAllocation_bound
#print axioms quadraticRankAllocation_tendsto_zero
end QuadraticRankAllocation

section FairCoinSupremumDomain
universe u ub uy
variable {S : Type u} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} {p : S→B} {μ : Measure B}
variable {Ω : Type u} [MeasurableSpace Ω]
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000

def FairProbabilityAffine (P : Y→Measure S) (A : Measure S→Measure Ω) : Prop :=
  (∀ i,IsProbabilityMeasure (A (P i))) ∧
  ∀ (I : Finset ℕ) (r : ℕ→Y) (w : ℕ→ℝ≥0),
    (∑ i∈I,w i)=1 →
    A (∑ i∈I,w i • P (r i))=∑ i∈I,w i • A (P (r i))

theorem FairProbabilityAffine.equalAverages {A : Measure S→Measure Ω}
    (h : FairProbabilityAffine P A) : FairSliceAffineTo P A := by
  refine ⟨h.1,?_⟩
  intro r I hI hR
  let c : ℝ≥0 := (I.card:ℝ≥0)⁻¹
  have hN : (I.card:ℝ≥0)≠0 := by exact_mod_cast (Finset.card_ne_zero.mpr hI)
  have hW : ∑ i∈I,c=1 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ hN
  unfold fairUniformMixture
  rw [Finset.smul_sum,Finset.smul_sum]
  choose j hj using hR
  simpa only [hj,Function.comp_apply] using h.2 I j (fun _=>c) hW

def FairCoinAdmissible (hMark : Option (Ω→B)) (T : Y→Measure Ω)
    (R : ℕ→Set B) (ε : ℝ) : Prop :=
  ∃ hProb : ∀ i,IsProbabilityMeasure (T i),
    letI (i : Y) : IsProbabilityMeasure (T i) := hProb i
    (∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j)) ∧
    (∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T i) (T j)≤ε) ∧
    match hMark with
    | none => μ (R 2)ᶜ=0 ∧ ∀ i,T i univ=P i univ
    | some q => Measurable q ∧ (∀ i,(T i).map q=μ) ∧ MarkedBasePasting P T p q

def FairLatticeCompetitor (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (hMark : Option (Ω→B)) (T : Y→Measure Ω) [∀ i,IsFiniteMeasure (T i)]
    (A : Measure S→Measure Ω) : Prop :=
  ∃ (D : PositiveBandArrow T P) (F : PositiveBandArrow P T),
    (∀ z,D.toSignedLinear (F.toSignedLinear z)=z) ∧
    (∀ z,(F.toSignedLinear z).1.totalVariation univ=z.1.totalVariation univ) ∧
    (∀ z,(F.toSignedLinear z).1.toJordanDecomposition.posPart=F.map z.1.toJordanDecomposition.posPart ∧
      (F.toSignedLinear z).1.toJordanDecomposition.negPart=F.map z.1.toJordanDecomposition.negPart) ∧
    (∀ i,A (P i)=F.map (P i)) ∧
    match hMark with
    | none => OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map
    | some q => MarkedPositiveArrowDecoder P T p q D ∧ SignedBandMapBase F.toSignedLinear p q

def FairCoinComparison (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (strict : Bool) (hMark : Option (Ω→B)) (T : Y→Measure Ω)
    [∀ i,IsFiniteMeasure (T i)] (A : Measure S→Measure Ω) : Prop :=
  FairProbabilityAffine P A ∧ (strict=true→FairLatticeCompetitor hp P hMark T A)

noncomputable def fairArrowMapTotal {T : Y→Measure Ω} (F : PositiveBandArrow P T) (ν : Measure S) : Measure Ω :=
  by
    classical
    exact if h : IsFiniteMeasure ν then @F.map ν h else 0

theorem fairArrowMapTotal_finite {T : Y→Measure Ω} (F : PositiveBandArrow P T)
    (ν : Measure S) [IsFiniteMeasure ν] :
    fairArrowMapTotal F ν=F.map ν := by simp only [fairArrowMapTotal,dite_eq_left ‹_›]

theorem fairArrowMapTotal_affine {T : Y→Measure Ω} (F : PositiveBandArrow P T)
    (hProb : ∀ i,IsProbabilityMeasure (F.map (P i))) : FairProbabilityAffine P (fairArrowMapTotal F) := by
  refine ⟨fun i=>(fairArrowMapTotal_finite F (P i)).symm ▸ hProb i,?_⟩
  classical
  intro I r w hW
  have hSum (J : Finset ℕ) :
      F.map (∑ i∈J,w i • P (r i))=∑ i∈J,w i • F.map (P (r i)) := by
    induction J using Finset.induction_on with
    | empty => simpa using F.zero
    | insert i J hi ih =>
      calc
        _ = F.map (w i • P (r i) + ∑ j∈J,w j • P (r j)) :=
          finiteDecoder_congr (D:=F.map) _ _ (Finset.sum_insert hi)
        _ = _ := by rw [F.add,F.smul,ih,Finset.sum_insert hi]
  simpa only [fairArrowMapTotal_finite] using hSum I

theorem fairCoinMarked_pasting_from_cuts (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (T : Measure S→Measure Ω)
    (hC : ∀ y {A : Set B},MeasurableSet A →
      T ((P y).restrict (p ⁻¹' A))=(T (P y)).restrict (q ⁻¹' A)) :
    MarkedBasePasting P (T ∘ P) p q := by
  intro A hA i j k he
  have h₁ : (P k).restrict (p ⁻¹' A)=(P i).restrict (p ⁻¹' A) := by
    rw [he,Measure.restrict_add,Measure.restrict_restrict (hp hA),Measure.restrict_restrict (hp hA)]
    simp only [inter_self,preimage_compl,inter_compl_self,Measure.restrict_empty,add_zero]
  have h₂ : (P k).restrict (p ⁻¹' Aᶜ)=(P j).restrict (p ⁻¹' Aᶜ) := by
    rw [he,Measure.restrict_add,Measure.restrict_restrict (hp hA.compl),Measure.restrict_restrict (hp hA.compl)]
    simp only [inter_self,preimage_compl,compl_inter_self,Measure.restrict_empty,zero_add]
  simp only [Function.comp_apply]
  rw [←hC i hA,←hC j hA.compl,←h₁,←h₂,hC k hA,hC k hA.compl,preimage_compl,
    Measure.restrict_add_restrict_compl (hq hA)]

/-- Nonnegative lower bounds on the infimum of the worst-state errors of
one eligible actual encoder. -/
def fairCoinScoreSet (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)] (μ : Measure B)
    (R : ℕ→Set B) (strict : Bool) (ε : ℝ) : Set ℝ :=
  {a | 0≤a ∧ a≤1 ∧ ∃ (Ω : Type u) (m : MeasurableSpace Ω),
    letI := m
    ∃ (mark : Option (Ω→B)) (T : Y→Measure Ω) (hT : ∀ i,IsProbabilityMeasure (T i)),
      letI (i : Y) := hT i
      FairCoinAdmissible (P:=P) (p:=p) (μ:=μ) mark T R ε ∧
      ∀ A,FairCoinComparison hp P strict mark T A → a≤⨆ i,overlapDistance (T i) (A (P i))}

noncomputable def fairCoinSquareModulus (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)] (μ : Measure B)
    (R : ℕ→Set B) (strict : Bool) (ε : ℝ) : ℝ :=
  sSup (insert 0 (fairCoinScoreSet hp P μ R strict ε))

theorem fairCoinScore_bdd (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)] (μ : Measure B)
    (R : ℕ→Set B) (strict : Bool) (ε : ℝ) :
    BddAbove (insert 0 (fairCoinScoreSet hp P μ R strict ε)) := by
  refine ⟨1,?_⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with h|h
  · simpa [h]
  · exact h.2.1

theorem fairCoinSquareModulus_nonneg (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)] (μ : Measure B)
    (R : ℕ→Set B) (strict : Bool) (ε : ℝ) : 0≤fairCoinSquareModulus hp P μ R strict ε :=
  le_csSup (fairCoinScore_bdd hp P μ R strict ε) (mem_insert _ _)

theorem fair_outcome_errors_bdd (T : Y→Measure Ω) (hT : ∀ i,IsProbabilityMeasure (T i))
    (A : Measure S→Measure Ω) : BddAbove (range fun i=>overlapDistance (T i) (A (P i))) := by
  refine ⟨1,?_⟩
  rintro _ ⟨i,rfl⟩
  letI := hT i
  exact (overlapDistance_le_mass _ _).trans_eq (by rw [measure_univ,ENNReal.toReal_one])

noncomputable def fairCoinD2 (μ : Measure B) (R : ℕ→Set B) (ε : ℝ) : ℝ :=
  quadraticRankAllocation (μ.restrict (fairFiniteRankPart R)) (fairFiniteRankLogTwo R) ε

theorem fairCoinD2_nonneg (μ : Measure B) [IsFiniteMeasure μ] {R : ℕ→Set B}
    (hR : ∀ n,MeasurableSet (R n)) {ε : ℝ} (hε : 0≤ε) :
    0≤fairCoinD2 μ R ε :=
  le_csSup (quadraticAllocationSet_upper _ _ (fairFiniteRankLogTwo_measurable hR) fairFiniteRankLogTwo_nonneg _)
    (zero_mem_quadraticAllocationSet _ _ hε)

theorem fairCoinD2_left_test (μ : Measure B) [IsFiniteMeasure μ] {R : ℕ→Set B}
    (hR : ∀ n,MeasurableSet (R n)) {ε : ℝ}
    (d : B→ℝ) (hd : Measurable d) (hD : ∀ x,d x∈Icc (0:ℝ) 1)
    (hb : (∫ x in fairFiniteRankPart R,(d x)^2 ∂μ)≤ε) :
    (∫ x in fairFiniteRankPart R,min 1 (fairFiniteRankLogTwo R x*d x) ∂μ)≤fairCoinD2 μ R ε :=
  le_csSup (quadraticAllocationSet_upper _ _ (fairFiniteRankLogTwo_measurable hR) fairFiniteRankLogTwo_nonneg _)
    ⟨d,hd,hD,hb,rfl⟩

theorem fairCoinD2_tendsto (μ : Measure B) [IsProbabilityMeasure μ] {R : ℕ→Set B}
    (hR : ∀ n,MeasurableSet (R n)) :
    Tendsto (fairCoinD2 μ R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply quadraticRankAllocation_tendsto_zero
  · rw [Measure.restrict_apply_univ]
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))).trans_eq
      (by rw [measure_univ,ENNReal.toReal_one])
  · exact fairFiniteRankLogTwo_measurable hR
  · exact fairFiniteRankLogTwo_nonneg

theorem fairCoinRadiusD2 (μ : Measure B) [IsFiniteMeasure μ] {R : ℕ→Set B}
    (hR : ∀ n,MeasurableSet (R n)) {θ : Measure B} (hθ : θ≤μ)
    {ε : ℝ} (hε : (θ univ).toReal≤ε) :
    (∫ x in fairFiniteRankPart R,min 1 (fairFiniteRankLogTwo R x*fairSquareRadius μ θ x) ∂μ)≤fairCoinD2 μ R ε := by
  apply fairCoinD2_left_test μ hR _ (fairSquareRadius_measurable μ θ) (fairSquareRadius_bounds μ θ)
  let d := fairSquareRadius μ θ
  have hD : ∀ x,d x^2∈Icc (0:ℝ) 1 := fun x=>⟨sq_nonneg _,by
    nlinarith [mul_nonneg (fairSquareRadius_bounds μ θ x).1 (sub_nonneg.mpr (fairSquareRadius_bounds μ θ x).2)]⟩
  have hI := threshold_real_bounded_integrable μ ((fairSquareRadius_measurable μ θ).pow_const 2) hD
  exact (setIntegral_le_integral hI (ae_of_all _ (fun x=>sq_nonneg (d x)))).trans
    ((fairSquareRadius_budget μ θ hθ).trans_le hε)

theorem fairSlice_mass (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) [IsProbabilityMeasure μ] (i : Y) :
    P i univ=1 := by
  have h := congrArg (fun a : Measure B=>a univ) (hP i)
  simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,measure_univ] using h

theorem fairArrowProbability_of_mass [IsProbabilityMeasure μ]
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) {T : Y→Measure Ω} (F : PositiveBandArrow P T)
    (hMass : ∀ (ν : Measure S) [IsFiniteMeasure ν],CountablyGeneratedAC P ν→F.map ν univ=ν univ) :
    ∀ i,IsProbabilityMeasure (F.map (P i)) :=
  fun i=>⟨(hMass _ (CountablyGeneratedAC.generator P i)).trans (fairSlice_mass hp hP i)⟩

theorem fairArrowComparison_of_signed
    (hp : Measurable p) {T : Y→Measure Ω} [∀ i,IsFiniteMeasure (T i)]
    (mark : Option (Ω→B)) (strict : Bool) (D : PositiveBandArrow T P) (F : PositiveBandArrow P T)
    (hP' : ∀ i,IsProbabilityMeasure (F.map (P i)))
    (hL : ∀ z,D.toSignedLinear (F.toSignedLinear z)=z)
    (hV : ∀ z,(F.toSignedLinear z).1.totalVariation univ=z.1.totalVariation univ)
    (hJ : ∀ z,(F.toSignedLinear z).1.toJordanDecomposition.posPart=F.map z.1.toJordanDecomposition.posPart ∧
      (F.toSignedLinear z).1.toJordanDecomposition.negPart=F.map z.1.toJordanDecomposition.negPart)
    (hD : match mark with
      | none => OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map
      | some q => MarkedPositiveArrowDecoder P T p q D ∧ SignedBandMapBase F.toSignedLinear p q) :
    FairCoinComparison hp P strict mark T (fairArrowMapTotal F) :=
  ⟨fairArrowMapTotal_affine F hP',fun _=>⟨D,F,hL,hV,hJ,fun i=>fairArrowMapTotal_finite F (P i),hD⟩⟩

theorem fairCoinActualCompetitor_upper (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    {T : Y→Measure Ω} (hProb : ∀ i,IsProbabilityMeasure (T i))
    (strict : Bool) (mark : Option (Ω→B)) (ε : ℝ)
    (hE : FairCoinAdmissible (P:=P) (p:=p) (μ:=μ) mark T R ε) :
    letI (i : Y) := hProb i
    ∃ A,FairCoinComparison hp P strict mark T A ∧
      ∀ i,overlapDistance (T i) (A (P i))≤(μ (⋂ n,R n)).toReal+8*fairCoinD2 μ R ε := by
  letI (i : Y) := hProb i
  obtain ⟨hQ,hIso,hGain,hE⟩ := hE
  cases mark with
  | none =>
    obtain ⟨h₂,hM⟩ := hE
    obtain ⟨D,S₀,I,hD,hI,SI,hS,θ,hθ,hθE,hApprox⟩ :=
      fairCoinUnmarked_upper_actual hp hP hFull hLevel hR h₂ z hM hIso ε hGain
    let F : PositiveBandArrow P T := ⟨I,hI.finite,hI.image,hI.add,hI.smul⟩
    have hSF : F.toSignedLinear=SI := by
      apply bandLinear_ext_on_positive
      intro ν _ hν
      apply Subtype.ext
      exact (F.signedVal_positive ν hν).trans (hS.sectionPositive ν hν).symm
    have hL : ∀ x,D.toSignedLinear (F.toSignedLinear x)=x := hSF.symm ▸ hS.recover
    have hV : ∀ x,(F.toSignedLinear x).1.totalVariation univ=x.1.totalVariation univ := hSF.symm ▸ hS.sectionTV
    have hJ : ∀ x,(F.toSignedLinear x).1.toJordanDecomposition.posPart=F.map x.1.toJordanDecomposition.posPart ∧
        (F.toSignedLinear x).1.toJordanDecomposition.negPart=F.map x.1.toJordanDecomposition.negPart :=
      hSF.symm ▸ hS.sectionJordan
    have hF := fairArrowProbability_of_mass hp hP F hI.mass
    refine ⟨fairArrowMapTotal F,fairArrowComparison_of_signed hp none strict D F hF hL hV hJ hD,?_⟩
    intro i
    letI := hF i
    have hm : (T i) univ=(F.map (P i)) univ := by rw [measure_univ,measure_univ]
    rw [fairArrowMapTotal_finite F (P i),overlapDistance_eq_half_totalVariation (T i) (F.map (P i)) hm]
    have h := fairCoinRadiusD2 μ (fun n=>(hLevel n).1) hθ hθE
    exact (hApprox i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (show 0≤(8:ℝ) by norm_num)))
  | some q =>
    obtain ⟨hq,hQ,hPaste⟩ := hE
    obtain ⟨D,I,hD,hI,SI,hS,hBase,θ,hθ,hθE,hApprox⟩ :=
      fairCoinMarked_upper_actual hp hq hP hQ hFull hPaste hLevel hR z hIso ε hGain
    let F := hI.toPositiveArrow
    have hSF : F.toSignedLinear=SI := by
      apply bandLinear_ext_on_positive
      intro ν _ hν
      apply Subtype.ext
      exact (F.signedVal_positive ν hν).trans (hS.positive ν hν).symm
    have hD' : (hD.toPositiveArrow hp hq).toSignedLinear=D.toArrow.toSignedLinear := by
      apply bandLinear_ext_on_positive
      intro ν _ hν
      apply Subtype.ext
      exact ((hD.toPositiveArrow hp hq).signedVal_positive ν hν).trans
        (D.toArrow.signedVal_positive ν hν).symm
    have hL : ∀ x,D.toArrow.toSignedLinear (F.toSignedLinear x)=x := by
      simpa only [hSF,←hD'] using hS.recover
    have hV (x) : (F.toSignedLinear x).1.totalVariation univ=x.1.totalVariation univ := by
      have h := hS.variation x 0
      simpa only [hSF,map_zero,Submodule.coe_zero,sub_zero] using h
    have hJ : ∀ x,(F.toSignedLinear x).1.toJordanDecomposition.posPart=F.map x.1.toJordanDecomposition.posPart ∧
        (F.toSignedLinear x).1.toJordanDecomposition.negPart=F.map x.1.toJordanDecomposition.negPart :=
      hSF.symm ▸ hS.sectionJordan
    have hF := fairArrowProbability_of_mass hp hP F (hI.mass hp hq)
    refine ⟨fairArrowMapTotal F,
      fairArrowComparison_of_signed hp (some q) strict D.toArrow F hF hL hV hJ ⟨D.toArrow_is_marked,hSF.symm ▸ hBase⟩,?_⟩
    intro i
    letI := hF i
    have hm : (T i) univ=(F.map (P i)) univ := by rw [measure_univ,measure_univ]
    rw [fairArrowMapTotal_finite F (P i),overlapDistance_eq_half_totalVariation (T i) (F.map (P i)) hm]
    have h := fairCoinRadiusD2 μ (fun n=>(hLevel n).1) hθ hθE
    exact (hApprox i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (show 0≤(8:ℝ) by norm_num)))

theorem fairCoinActualCompetitor_zero (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    {T : Y→Measure Ω} (hProb : ∀ i,IsProbabilityMeasure (T i))
    (strict : Bool) (mark : Option (Ω→B))
    (hE : FairCoinAdmissible (P:=P) (p:=p) (μ:=μ) mark T R 0) :
    letI (i : Y) := hProb i
    ∃ A,FairCoinComparison hp P strict mark T A ∧ ∀ i,A (P i)=T i := by
  letI (i : Y) := hProb i
  obtain ⟨hQ,hIso,hGain,hE⟩ := hE
  cases mark with
  | none =>
    obtain ⟨h₂,hM⟩ := hE
    obtain ⟨D,F,hD,hF⟩ := fairCoin_zero_unmarked_actual hp hP hFull hLevel h₂ hM hIso hGain
    refine ⟨fairArrowMapTotal F,fairArrowComparison_of_signed hp none strict D F
      (fun i=>(hF.row i).symm ▸ hProb i) hF.recover hF.variation hF.jordan hD,?_⟩
    intro i
    exact (fairArrowMapTotal_finite F (P i)).trans (hF.row i)
  | some q =>
    obtain ⟨hq,hQ,hPaste⟩ := hE
    obtain ⟨D,F,hF,hBase⟩ := fairCoin_zero_marked_actual hp hq hP hQ hFull hPaste hIso hGain
    refine ⟨fairArrowMapTotal F,fairArrowComparison_of_signed hp (some q) strict D.toArrow F
      (fun i=>(hF.row i).symm ▸ hProb i) hF.recover hF.variation hF.jordan ⟨D.toArrow_is_marked,hBase⟩,?_⟩
    intro i
    exact (fairArrowMapTotal_finite F (P i)).trans (hF.row i)

theorem fairCoinSquareModulus_upper (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (strict : Bool) {ε : ℝ} (hε : 0≤ε) :
    fairCoinSquareModulus hp P μ R strict ε≤(μ (⋂ n,R n)).toReal+8*fairCoinD2 μ R ε := by
  apply csSup_le ⟨0,mem_insert _ _⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl|ha
  · exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) (fairCoinD2_nonneg μ (fun n=>(hLevel n).1) hε))
  obtain ⟨_,_,Ω,m,mark,T,hProb,hE,hE'⟩ := ha
  letI := m
  letI (i : Y) := hProb i
  obtain ⟨A,hA,hApprox⟩ := fairCoinActualCompetitor_upper hp hP hFull hR hLevel z hProb strict mark ε hE
  exact (hE' A hA).trans (ciSup_le hApprox)

theorem fairCoinSquareModulus_zero (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (strict : Bool) :
    fairCoinSquareModulus hp P μ R strict 0=0 := by
  refine le_antisymm (csSup_le ⟨0,mem_insert _ _⟩ (fun a ha=>?_))
    (fairCoinSquareModulus_nonneg hp P μ R strict 0)
  rcases Set.mem_insert_iff.mp ha with rfl|ha
  · exact le_rfl
  obtain ⟨_,_,Ω,m,mark,T,hProb,hE,hE'⟩ := ha
  letI := m
  letI (i : Y) := hProb i
  obtain ⟨A,hA,hEq⟩ := fairCoinActualCompetitor_zero hp hP hFull hLevel hProb strict mark hE
  apply (hE' A hA).trans (ciSup_le (fun i=>?_))
  rw [hEq i]
  simp [overlapDistance]

theorem fairConstantProbabilityAffine (τ : Measure Ω) [IsProbabilityMeasure τ] :
    FairProbabilityAffine P (fun _=>τ) := by
  refine ⟨fun _=>inferInstance,?_⟩
  intro I r w hw
  rw [←Finset.sum_smul,hw,one_smul]

theorem fairCoinScore_of_marked_actual (hp : Measurable p) [IsProbabilityMeasure μ]
    {q : Ω→B} (hq : Measurable q) (R : ℕ→Set B) (strict : Bool) (ε a : ℝ)
    (T : Measure S→Measure Ω)
    (hProb : ∀ i,IsProbabilityMeasure (T (P i)))
    (hM : ∀ i,(T (P i)).map q=μ)
    (hCuts : ∀ i {C : Set B},MeasurableSet C→
      T ((P i).restrict (p ⁻¹' C))=(T (P i)).restrict (q ⁻¹' C))
    (hIso : ∀ i j,overlapDistance (T (P i)) (T (P j))=overlapDistance (P i) (P j))
    (hGain : letI (i : Y) := hProb i
      ∀ i j,fairBinaryRisk (P i) (P j)-fairBinaryRisk (T (P i)) (T (P j))≤ε)
    (hErr : ∀ A : Measure S→Measure Ω,FairSliceAffineTo P A →
      ∃ i,a≤overlapDistance (T (P i)) (A (P i))) :
    a≤fairCoinSquareModulus hp P μ R strict ε := by
  by_cases hs : 0≤a
  · have hOne : a≤1 := by
      let j : Y := Classical.choice ‹Nonempty Y›
      letI := hProb j
      obtain ⟨i,hi⟩ := hErr (fun _=>T (P j)) (fairConstantProbabilityAffine (P:=P) (T (P j))).equalAverages
      letI := hProb i
      exact hi.trans ((overlapDistance_le_mass _ _).trans_eq (by rw [measure_univ,ENNReal.toReal_one]))
    refine le_csSup (fairCoinScore_bdd hp P μ R strict ε) (mem_insert_of_mem _ ?_)
    refine ⟨hs,hOne,Ω,inferInstance,some q,T ∘ P,hProb,?_,?_⟩
    · exact ⟨hProb,hIso,hGain,hq,hM,fairCoinMarked_pasting_from_cuts hp hq T hCuts⟩
    · intro A hA
      obtain ⟨i,hi⟩ := hErr A hA.1.equalAverages
      exact hi.trans (le_ciSup (fair_outcome_errors_bdd (T ∘ P) hProb A) i)
  · exact (le_of_not_ge hs).trans (fairCoinSquareModulus_nonneg hp P μ R strict ε)

theorem fairCoinSquareModulus_rank_lower (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (strict : Bool) {ε : ℝ} (hε : 0≤ε) :
    (Real.log 2)/16*fairCoinD2 μ R ε≤fairCoinSquareModulus hp P μ R strict ε := by
  classical
  letI : MeasurableSpace Bool := ⊤
  letI : MeasurableSingletonClass Bool := ⟨fun _=>trivial⟩
  let V := fairFiniteRankPart R
  let C := Real.log 2/16
  let M := fairCoinSquareModulus hp P μ R strict ε
  have hC : 0<C := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hV : MeasurableSet V := MeasurableSet.iUnion (fun n=>(hLevel (n+2)).1.diff (hLevel (n+3)).1)
  suffices h : fairCoinD2 μ R ε≤M/C by
    change C*fairCoinD2 μ R ε≤M
    exact (mul_comm C _).le.trans ((le_div_iff₀ hC).mp h)
  apply csSup_le ⟨0,zero_mem_quadraticAllocationSet _ _ hε⟩
  rintro a ⟨d,hd,hD,hSpend,rfl⟩
  apply (le_div_iff₀ hC).mpr
  rw [mul_comm]
  let f := V.indicator d
  have hf := hd.indicator hV
  have hF (x : B) : f x∈Icc (0:ℝ) 1 := by
    by_cases hx : x∈V
    · simpa only [f,Set.indicator_of_mem hx] using hD x
    · simp [f,Set.indicator_of_notMem hx]
  have hSpent : (∫ x in V,(f x)^2 ∂μ)≤ε := by
    refine (integral_congr_ae ?_).trans_le hSpend
    filter_upwards [ae_restrict_mem hV] with x hx
    simp only [f,Set.indicator_of_mem hx]
  have hVal : (∫ x in V,min 1 (fairFiniteRankLogTwo R x*f x) ∂μ)=
      (∫ x in V,min 1 (fairFiniteRankLogTwo R x*d x) ∂μ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hV] with x hx
    simp only [f,Set.indicator_of_mem hx]
  by_contra! hbad
  let δ := (C*(∫ x in V,min 1 (fairFiniteRankLogTwo R x*d x) ∂μ)-M)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  obtain ⟨T,hT,hMap,hCut,hIso,hGain,hErr⟩ :=
    fairCoin_finite_allocation_lower hp hP hFull hR hLevel z ε δ hε hδ f hf hF
      (fun x hx=>Set.indicator_of_notMem hx _) hSpent
  have h := fairCoinScore_of_marked_actual hp (hp.comp measurable_snd) R strict ε
    (C*(∫ x in V,min 1 (fairFiniteRankLogTwo R x*f x) ∂μ)-δ)
    T hT hMap hCut hIso hGain hErr
  rw [hVal] at h
  change C*(∫ x in V,min 1 (fairFiniteRankLogTwo R x*d x) ∂μ)-δ≤M at h
  dsimp [δ] at h
  linarith

theorem fairCoinSquareModulus_infinite_lower (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (strict : Bool) {ε : ℝ} (hε : 0<ε) :
    (μ (⋂ n,R n)).toReal≤fairCoinSquareModulus hp P μ R strict ε := by
  classical
  let U := ⋂ n,R n
  let h := (μ U).toReal
  let M := fairCoinSquareModulus hp P μ R strict ε
  have hU : MeasurableSet U := MeasurableSet.iInter (fun n=>(hLevel n).1)
  have hi : EventInfiniteRank P p μ univ U := by
    intro C hC hCm hCp n
    have hPos : 0<μ (C∩R n) := by rwa [inter_eq_left.mpr (fun x hx=>mem_iInter.mp (hC hx) n)]
    exact (((hLevel n).2 C hCm).mp hPos).mono (fun x hx=>⟨hx,subset_univ _⟩)
  by_contra! hBad
  change M<h at hBad
  let δ := (h-M)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  let ζ := min (δ/2) 1
  have hζ : ζ∈Ioc (0:ℝ) 1 := ⟨lt_min (div_pos hδ (by norm_num)) zero_lt_one,min_le_right _ _⟩
  have hζ' : ζ≤δ/2 := min_le_left _ _
  obtain ⟨d,hd⟩ := exists_nat_gt (2/δ)
  have hdR : (0:ℝ)<d := (div_pos (by norm_num) hδ).trans hd
  have hdN : 0<d := by exact_mod_cast hdR
  have hD : 1/(d:ℝ)<δ/2 := by
    apply (div_lt_iff₀ hdR).mpr
    have h₁ := (div_lt_iff₀ hδ).mp hd
    nlinarith
  letI : MeasurableSpace (Fin d) := ⊤
  letI : MeasurableSingletonClass (Fin d) := ⟨fun _=>trivial⟩
  obtain ⟨T,hT,hMap,hCut,hIso,hGain,hErr⟩ :=
    fairCoin_infinite_part_physical hp hP hFull U hU hi hdN ζ hζ ε hε
  have hL := fairCoinScore_of_marked_actual hp (hp.comp measurable_snd) R strict ε
    (h*(1-ζ)-1/(d:ℝ)) T hT hMap hCut hIso hGain (fun A hA=>hErr A hA)
  have hh : h≤1 := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ (s:=U)))).trans_eq
    (by rw [measure_univ,ENNReal.toReal_one])
  have hProd : h*ζ≤δ/2 := (mul_le_of_le_one_left hζ.1.le hh).trans hζ'
  change h*(1-ζ)-1/(d:ℝ)≤M at hL
  dsimp [δ] at hD hProd
  linarith

theorem fairCoinSquareModulus_right_limit (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (strict : Bool) :
    Tendsto (fairCoinSquareModulus hp P μ R strict) (𝓝[>] (0:ℝ)) (𝓝 ((μ (⋂ n,R n)).toReal)) := by
  have hD := fairCoinD2_tendsto μ (fun n=>(hLevel n).1)
  have hUp : Tendsto (fun ε=>(μ (⋂ n,R n)).toReal+8*fairCoinD2 μ R ε) (𝓝[>] (0:ℝ))
      (𝓝 ((μ (⋂ n,R n)).toReal)) := by
    have hM : Tendsto (fun ε=>(8:ℝ)*fairCoinD2 μ R ε) (𝓝[>] (0:ℝ)) (𝓝 (8*0)) :=
      tendsto_const_nhds.mul hD
    have hC : Tendsto (fun _ : ℝ=>(μ (⋂ n,R n)).toReal) (𝓝[>] (0:ℝ))
        (𝓝 ((μ (⋂ n,R n)).toReal)) := tendsto_const_nhds
    simpa only [mul_zero,add_zero] using hC.add hM
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact fairCoinSquareModulus_infinite_lower hp hP hFull hLevel strict (show 0<ε from hε)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact fairCoinSquareModulus_upper hp hP hFull hR hLevel z strict (show 0<ε from hε).le

/-- Printed Theorem 12.4.1, including the literal same-observation affine
and marked signed-lattice versions, zero error, and the right limit. -/
theorem printed_one_fair_coin (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ) :
    ∃ R : ℕ→Set B, Antitone R ∧
      (∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∀ strict : Bool,
      (∀ ε>0, max (μ (⋂ n,R n)).toReal (Real.log 2/16*fairCoinD2 μ R ε)≤
          fairCoinSquareModulus hp P μ R strict ε ∧
        fairCoinSquareModulus hp P μ R strict ε≤(μ (⋂ n,R n)).toReal+8*fairCoinD2 μ R ε) ∧
      fairCoinSquareModulus hp P μ R strict 0=0 ∧
      Tendsto (fairCoinSquareModulus hp P μ R strict) (𝓝[>] (0:ℝ)) (𝓝 ((μ (⋂ n,R n)).toReal)) ∧
      (IsCompact (range fun y=>physicalWeakRead (P y)) ↔
        Tendsto (fairCoinSquareModulus hp P μ R strict) (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  obtain ⟨R,hR,hLevel,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFull
  refine ⟨R,hR,hLevel,fun strict=>?_⟩
  have hLimit := fairCoinSquareModulus_right_limit hp hP hFull hR hLevel z strict
  refine ⟨fun ε hε=>⟨max_le (fairCoinSquareModulus_infinite_lower hp hP hFull hLevel strict hε)
      (fairCoinSquareModulus_rank_lower hp hP hFull hR hLevel z strict hε.le),
      fairCoinSquareModulus_upper hp hP hFull hR hLevel z strict hε.le⟩,
    fairCoinSquareModulus_zero hp hP hFull hLevel strict,hLimit,?_⟩
  rw [weakCompact_iff_literal_infinite_rank P hp μ hP hFull hLevel]
  constructor
  · intro he
    simpa only [he,ENNReal.toReal_zero] using hLimit
  · intro he
    have hT := tendsto_nhds_unique hLimit he
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp hT

#print axioms printed_one_fair_coin
end FairCoinSupremumDomain

end
end InvariantsAndUniversality.MeasureGeometry
