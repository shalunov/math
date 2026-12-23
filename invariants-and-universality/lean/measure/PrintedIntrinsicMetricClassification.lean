
module
public import PrintedSharpFiniteRisks
import all PrintedSharpFiniteRisks
import all PrintedInformationInterval
import all PrintedThresholdUpperChannel
public import MeasureGeometry
import all MeasureGeometry
public import MeasureSigmaJoin
public section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.StatisticalExperiments InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology CompactlySupported
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section SubsetProfileInterface
variable {I : Type*} [DecidableEq I]

abbrev SubsetProfileWeights (I : Type*) [DecidableEq I] :=
  (F : Finset I) → ThresholdMasks F → ℝ≥0∞

def subsetProfilePairSum (w : SubsetProfileWeights I) (F : Finset I) (i j : I) : ℝ≥0∞ :=
  ∑ A : ThresholdMasks F,if i∈A.val ∧ j∈A.val then w F A else 0

def subsetProfileRestrictionSum (w : SubsetProfileWeights I) (F H : Finset I)
    (A : ThresholdMasks F) : ℝ≥0∞ :=
  ∑ B : ThresholdMasks H,if B.val∩F=A.val then w H B else 0

structure CoherentSubsetProfile (w : SubsetProfileWeights I) : Prop where
  bound : ∀ F A,w F A≤1
  empty : ∀ F (A : ThresholdMasks F), A.val=∅ → w F A=0
  one : ∀ F i,i∈F → subsetProfilePairSum w F i i=1
  restrict : ∀ F H (_hFH : F⊆H) (A : ThresholdMasks F), A.val.Nonempty →
    w F A=subsetProfileRestrictionSum w F H A

abbrev SubsetProfileFor (d : I→I→ℝ) (w : SubsetProfileWeights I) : Prop :=
  CoherentSubsetProfile w ∧ ∀ F i j,i∈F → j∈F → subsetProfilePairSum w F i j=ENNReal.ofReal (1-d i j)

abbrev LocalSubsetProfileWeights (F : Finset I) := ThresholdMasks F→ℝ≥0∞

structure FeasibleLocalSubsetProfile (d : I→I→ℝ) (F : Finset I) (w : LocalSubsetProfileWeights F) : Prop where
  bound : ∀ A,w A≤1
  empty : ∀ A : ThresholdMasks F,A.val=∅→w A=0
  pair : ∀ i j,i∈F→j∈F→(∑ A : ThresholdMasks F,if i∈A.val ∧ j∈A.val then w A else 0)
    =ENNReal.ofReal (1-d i j)

end SubsetProfileInterface

section FiniteMaskAtomicLaws
variable {I : Type*} [DecidableEq I]
local instance projectionCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

def characteristicMaskPoint (B : Finset I) : ThresholdCube I := fun i=>decide (i∈B)

theorem characteristicMaskPoint_pattern {F : Finset I} (A : ThresholdMasks F) (B : Finset I) :
    characteristicMaskPoint B∈thresholdPattern F A.val ↔ B∩F=A.val := by
  rw [thresholdPattern_mem_iff]
  have he : F.filter (fun j=>characteristicMaskPoint B j=true)=B∩F := by
    ext j
    simp [characteristicMaskPoint,and_comm]
  rw [he]

def finiteMaskAtomicLaw (H : Finset I) (w : LocalSubsetProfileWeights H) (i : I) :
    Measure (ThresholdCube I) :=
  ∑ B : ThresholdMasks H,if i∈B.val then w B • Measure.dirac (characteristicMaskPoint B.val) else 0

theorem finiteMaskAtomicLaw_mass (H : Finset I) (w : LocalSubsetProfileWeights H) (i : I) :
    finiteMaskAtomicLaw H w i univ=∑ B : ThresholdMasks H,if i∈B.val then w B else 0 := by
  unfold finiteMaskAtomicLaw
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro B _
  split <;> simp [Measure.smul_apply]

theorem finiteMaskAtomicLaw_fin (H : Finset I) (w : LocalSubsetProfileWeights H)
    (hw : ∀ B,w B≤1) (i : I) : IsFiniteMeasure (finiteMaskAtomicLaw H w i) := by
  refine ⟨?_⟩
  rw [finiteMaskAtomicLaw_mass]
  exact ENNReal.sum_lt_top.mpr (fun B _=>
    by split <;> (first | exact (hw B).trans_lt (by simp) | simp))

theorem finiteMaskAtomicLaw_pattern (F H : Finset I) (w : LocalSubsetProfileWeights H)
    (A : ThresholdMasks F) (i : I) :
    finiteMaskAtomicLaw H w i (thresholdPattern F A.val)=
      ∑ B : ThresholdMasks H,if i∈B.val ∧ B.val∩F=A.val then w B else 0 := by
  unfold finiteMaskAtomicLaw
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro B _
  by_cases hB:i∈B.val
  · rw [ite_eq_left hB,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply' _ (thresholdPattern_clopen F A.val).1.measurableSet]
    by_cases he:B.val∩F=A.val
    · have hP := (characteristicMaskPoint_pattern A B.val).mpr he
      simp [hB,he,Set.indicator_of_mem hP]
    · have hP := mt (characteristicMaskPoint_pattern A B.val).mp he
      simp [hB,he,Set.indicator_of_notMem hP]
  · simp [hB]

#print axioms finiteMaskAtomicLaw_pattern
end FiniteMaskAtomicLaws

section CoherentProfileRealization
variable {I : Type*} [DecidableEq I]
local instance profileCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

theorem finiteMaskAtomicLaw_of_coherence (w : SubsetProfileWeights I) (hw : CoherentSubsetProfile w)
    (F H : Finset I) (hFH : F⊆H) (A : ThresholdMasks F) (i : I) (hi : i∈A.val) :
    finiteMaskAtomicLaw H (w H) i (thresholdPattern F A.val)=w F A := by
  rw [finiteMaskAtomicLaw_pattern,hw.restrict F H hFH A ⟨i,hi⟩,subsetProfileRestrictionSum]
  apply Finset.sum_congr rfl
  intro B _
  by_cases hB:B.val∩F=A.val
  · have h : i∈B.val := (Finset.mem_inter.mp (hB.symm ▸ hi)).1
    simp [hB,h]
  · simp [hB]

theorem compactRadon_clopenEvaluation_continuous {C : Set (ThresholdCube I)} (hC : IsClopen C) :
    Continuous (fun ν : CompactRadonFiniteMeasure (ThresholdCube I) => (ν.1 : Measure (ThresholdCube I)) C) := by
  have he : (fun ν : CompactRadonFiniteMeasure (ThresholdCube I) => (ν.1 : Measure (ThresholdCube I)) C) =
      (fun ν : CompactRadonFiniteMeasure (ThresholdCube I) => (ν.1.restrict C).mass : _→ℝ≥0∞) := by
    funext ν
    change (ν.1 : Measure (ThresholdCube I)) C=
      (((((ν.1 : Measure (ThresholdCube I)).restrict C) univ).toNNReal):ℝ≥0∞)
    rw [ENNReal.coe_toNNReal (measure_ne_top _ _),Measure.restrict_apply_univ]
  rw [he]
  exact ENNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp
    ((Phi27.narrow_clopenRestrict_continuous hC).comp continuous_subtype_val))


theorem compactRadonize_clopenEvaluation (ν : FiniteMeasure (ThresholdCube I))
    {C : Set (ThresholdCube I)} (hC : IsClopen C) :
    ((compactRadonize ν).1 : Measure (ThresholdCube I)) C=(ν : Measure (ThresholdCube I)) C := by
  have h := compactRadonize_test ν
    (CompactlySupportedContinuousMap.continuousMapEquiv (clopenRealIndicator C hC))
  change (∫ x, C.indicator (1 : ThresholdCube I→ℝ) x ∂((compactRadonize ν).1 : Measure (ThresholdCube I)))=
    ∫ x, C.indicator (1 : ThresholdCube I→ℝ) x ∂(ν : Measure (ThresholdCube I)) at h
  rw [integral_indicator_one hC.1.measurableSet,integral_indicator_one hC.1.measurableSet] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

theorem coherentProfile_realize_row (w : SubsetProfileWeights I) (hw : CoherentSubsetProfile w) (i : I) :
    ∃ (ν : CompactRadonFiniteMeasure (ThresholdCube I)),
      (ν.1 : Measure (ThresholdCube I)) univ=1 ∧
      ∀ F (A : ThresholdMasks F), i∈A.val → (ν.1 : Measure (ThresholdCube I)) (thresholdPattern F A.val)=w F A := by
  let C (H : Finset I) := {ν : CompactRadonFiniteMeasure (ThresholdCube I) |
    (ν.1 : Measure (ThresholdCube I)) univ=1 ∧
    ∀ F (A : ThresholdMasks F),F⊆H→i∈A.val→(ν.1 : Measure (ThresholdCube I)) (thresholdPattern F A.val)=w F A}
  have hClosed (H : Finset I) : IsClosed (C H) := by
    have he : C H = {ν : CompactRadonFiniteMeasure (ThresholdCube I) |
      (ν.1 : Measure (ThresholdCube I)) univ=1} ∩
      ⋂ (F : Finset I),⋂ (A : ThresholdMasks F),⋂ (_ : F⊆H),⋂ (_ : i∈A.val),
        {ν : CompactRadonFiniteMeasure (ThresholdCube I) |
          (ν.1 : Measure (ThresholdCube I)) (thresholdPattern F A.val)=w F A} := by
      ext ν
      simp [C]
    rw [he]
    refine (isClosed_eq (compactRadon_clopenEvaluation_continuous isClopen_univ) continuous_const).inter ?_
    refine isClosed_iInter (fun F=>isClosed_iInter (fun A=>isClosed_iInter (fun _=>isClosed_iInter (fun _=>?_))))
    exact isClosed_eq (compactRadon_clopenEvaluation_continuous (thresholdPattern_clopen F A.val)) continuous_const
  have hComp (H : Finset I) : IsCompact (C H) :=
    (compactRadon_budget_isCompact 1 (by simp)).of_isClosed_subset (hClosed H) (fun _ hν=>hν.1.le)
  have hNon (H : Finset I) : (C H).Nonempty := by
    let H' := insert i H
    let ν := finiteMaskAtomicLaw H' (w H') i
    letI : IsFiniteMeasure ν := finiteMaskAtomicLaw_fin H' (w H') (hw.bound H') i
    let fν : FiniteMeasure (ThresholdCube I) := ⟨ν,inferInstance⟩
    refine ⟨compactRadonize fν,?_⟩
    constructor
    · rw [compactRadonize_univ]
      change ν univ=1
      have h := hw.one H' i (Finset.mem_insert_self i H)
      unfold subsetProfilePairSum at h
      simpa only [finiteMaskAtomicLaw_mass,ν,and_self] using h
    · intro F A hF hi
      rw [compactRadonize_clopenEvaluation fν (thresholdPattern_clopen F A.val)]
      exact finiteMaskAtomicLaw_of_coherence w hw F H' (hF.trans (Finset.subset_insert i H)) A i hi
  have hDir : Directed (·≥·) C := by
    intro H K
    refine ⟨H∪K,?_,?_⟩
    · exact fun ν hν=>⟨hν.1,fun F A hFH hi=>hν.2 F A (hFH.trans Finset.subset_union_left) hi⟩
    · exact fun ν hν=>⟨hν.1,fun F A hFK hi=>hν.2 F A (hFK.trans Finset.subset_union_right) hi⟩
  obtain ⟨ν,hν⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hDir hNon hComp hClosed
  refine ⟨ν,(mem_iInter.mp hν ∅).1,fun F A hi=>(mem_iInter.mp hν F).2 F A Finset.Subset.rfl hi⟩

#print axioms coherentProfile_realize_row
end CoherentProfileRealization

section CanonicalProfileExperiment
variable {I : Type*} [DecidableEq I]
local instance canonicalProfileCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

variable (w : SubsetProfileWeights I) (hw : CoherentSubsetProfile w)

noncomputable def subsetProfileExperiment (i : I) : Measure (ThresholdCube I) :=
  (coherentProfile_realize_row w hw i).choose.1

instance subsetProfileExperiment_probability (i : I) :
    IsProbabilityMeasure (subsetProfileExperiment w hw i) :=
  ⟨(coherentProfile_realize_row w hw i).choose_spec.1⟩

instance subsetProfileExperiment_regular (i : I) : (subsetProfileExperiment w hw i).Regular :=
  (coherentProfile_realize_row w hw i).choose.property

theorem subsetProfileExperiment_pattern (F : Finset I) (A : ThresholdMasks F) {i : I} (hi : i∈A.val) :
    subsetProfileExperiment w hw i (thresholdPattern F A.val)=w F A :=
  (coherentProfile_realize_row w hw i).choose_spec.2 F A hi

def fullMask (F : Finset I) : ThresholdMasks F :=
  ⟨F,Finset.mem_powerset.mpr Finset.Subset.rfl⟩

theorem thresholdPattern_full (F : Finset I) :
    (thresholdPattern F F : Set (ThresholdCube I))=cubeUpAll F := by
  rw [thresholdPattern,Finset.sdiff_self,cubeSignedMask_empty]

theorem subsetProfileExperiment_upFull (F : Finset I) {i : I} (hi : i∈F) :
    subsetProfileExperiment w hw i (cubeUpAll F)=w F (fullMask F) := by
  rw [← thresholdPattern_full]
  exact subsetProfileExperiment_pattern w hw F (fullMask F) hi

theorem subsetProfileExperiment_coord (i : I) :
    (subsetProfileExperiment w hw i).restrict (coordUp i)=subsetProfileExperiment w hw i := by
  have hh := hw.one {i} i (Finset.mem_singleton_self i)
  unfold subsetProfilePairSum at hh
  rw [Finset.sum_eq_single (fullMask {i})] at hh
  · have he : w {i} (fullMask {i})=1 := by simpa [fullMask] using hh
    have hset : (cubeUpAll {i} : Set (ThresholdCube I))=coordUp i := by simp [cubeUpAll]
    refine Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self ?_
    rw [Measure.restrict_apply_univ,← hset,subsetProfileExperiment_upFull w hw {i} (Finset.mem_singleton_self i),
      he,measure_univ]
  · intro B _ hB
    have hN : i∉B.val := by
      intro h
      have h' : B.val⊆{i} := Finset.mem_powerset.mp B.property
      exact hB (Subtype.ext (Finset.Subset.antisymm h' (Finset.singleton_subset_iff.mpr h)))
    simp [hN]
  · simp

theorem subsetProfileExperiment_overlap (i j : I) :
    (subsetProfileExperiment w hw i).restrict (coordUp j)=
      (subsetProfileExperiment w hw j).restrict (coordUp i) := by
  let p := subsetProfileExperiment w hw i
  let q := subsetProfileExperiment w hw j
  letI : (p.restrict (coordUp j)).Regular := ordinary_finite_regular_of_ac Measure.restrict_le_self.absolutelyContinuous
  letI : (q.restrict (coordUp i)).Regular := ordinary_finite_regular_of_ac Measure.restrict_le_self.absolutelyContinuous
  change p.restrict (coordUp j)=q.restrict (coordUp i)
  apply cubeLaw_eq_of_positive_moments
  intro B
  rw [Measure.restrict_apply (cubeUpAll_clopen B).1.measurableSet,
    Measure.restrict_apply (cubeUpAll_clopen B).1.measurableSet,← cubeUpAll_insert,← cubeUpAll_insert]
  have hp : p (cubeUpAll (insert j B))=p (cubeUpAll (insert i (insert j B))) := by
    rw [cubeUpAll_insert i (insert j B),← Measure.restrict_apply (cubeUpAll_clopen (insert j B)).1.measurableSet]
    change _=(subsetProfileExperiment w hw i).restrict (coordUp i) (cubeUpAll (insert j B))
    rw [subsetProfileExperiment_coord w hw i]
  have hq : q (cubeUpAll (insert i B))=q (cubeUpAll (insert j (insert i B))) := by
    rw [cubeUpAll_insert j (insert i B),← Measure.restrict_apply (cubeUpAll_clopen (insert i B)).1.measurableSet]
    change _=(subsetProfileExperiment w hw j).restrict (coordUp j) (cubeUpAll (insert i B))
    rw [subsetProfileExperiment_coord w hw j]
  rw [hp,hq,Finset.insert_comm j i B]
  unfold p q
  rw [subsetProfileExperiment_upFull w hw _ (Finset.mem_insert_self i _),
    subsetProfileExperiment_upFull w hw _ (Finset.mem_insert_of_mem (Finset.mem_insert_self j _))]

theorem finite_meet_of_cubeRows {P : I→Measure (ThresholdCube I)} [∀ i,IsFiniteMeasure (P i)]
    (hS : ∀ i,(P i).restrict (coordUp i)=P i)
    (hO : ∀ i j,(P i).restrict (coordUp j)=(P j).restrict (coordUp i))
    (F : Finset I) {i : I} (hi : i∈F) :
    stateMeet P F ⟨i,hi⟩=(P i).restrict (cubeUpAll F) := by
  have hF : MeasurableSet (cubeUpAll F) := (cubeUpAll_clopen F).1.measurableSet
  have hC (j : I) : MeasurableSet (coordUp j) := (coordUp_clopen j).1.measurableSet
  have hSubset (j : I) (hj : j∈F) : cubeUpAll F⊆coordUp j := by
    intro z hz
    exact mem_iInter.mp (mem_iInter.mp hz j) hj
  apply le_antisymm
  · intro C
    let m := stateMeet P F ⟨i,hi⟩
    have hle (j : I) (hj : j∈F) : m≤P j := stateMeet_le _ _ ⟨i,hi⟩ hj
    letI : IsFiniteMeasure m := isFiniteMeasure_of_le _ (hle i hi)
    have hn : m (cubeUpAll F)ᶜ=0 := by
      have he : (cubeUpAll F)ᶜ=⋃ j : F,(coordUp j.val)ᶜ := by ext z; simp [cubeUpAll]
      rw [he]
      apply measure_iUnion_null
      intro j
      have hz := congrArg (fun ν : Measure (ThresholdCube I) => ν (coordUp j.val)ᶜ) (hS j.val)
      rw [Measure.restrict_apply (hC j.val).compl,compl_inter_self,measure_empty] at hz
      exact le_antisymm (((hle j.val j.property) _).trans hz.symm.le) (by positivity)
    have e : m.restrict (cubeUpAll F)=m := by
      apply Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self
      rw [Measure.restrict_apply_univ,← measure_add_measure_compl hF,hn,add_zero]
    exact (congrArg (fun z : Measure (ThresholdCube I) => z C) e).symm.le.trans
      ((Measure.restrict_mono Subset.rfl (hle i hi)) C)
  · apply stateMeet_greatest _ _ ⟨i,hi⟩
    intro j hj
    have hx : ((P i).restrict (coordUp j)).restrict (cubeUpAll F)=(P i).restrict (cubeUpAll F) := by
      rw [Measure.restrict_restrict hF,inter_eq_left.mpr (hSubset j hj)]
    rw [← hx,hO i j]
    exact Measure.restrict_le_self.trans Measure.restrict_le_self

theorem subsetProfileExperiment_eq_threshold :
    subsetProfileExperiment w hw=thresholdExperiment (subsetProfileExperiment w hw) := by
  funext i
  letI : Nonempty I := ⟨i⟩
  apply thresholdExperiment_canonical _ _ _ (subsetProfileExperiment_coord w hw i)
  intro F hi
  rw [finite_meet_of_cubeRows (subsetProfileExperiment_coord w hw) (subsetProfileExperiment_overlap w hw) F hi,
    Measure.restrict_apply_univ]

#print axioms subsetProfileExperiment_eq_threshold
end CanonicalProfileExperiment

section ProfileOfExperiment
variable {I X : Type*} [DecidableEq I] [Nonempty I] [MeasurableSpace X]
local instance sourceProfileCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]

def experimentSubsetProfile : SubsetProfileWeights I :=
  fun F A=>maskCarrier P F A univ

theorem experimentSubsetProfile_eq_weight (F : Finset I) (A : ThresholdMasks F) (hA : A.val.Nonempty) :
    experimentSubsetProfile P F A=thresholdPatternWeight P F A.val hA :=
  maskCarrier_mass P F A hA

theorem thresholdPattern_pos_subset {F B : Finset I} {i : I} (hi : i∈B) :
    (thresholdPattern F B : Set (ThresholdCube I))⊆coordUp i := by
  intro z hz
  exact mem_iInter.mp (mem_iInter.mp hz.1 i) hi

theorem thresholdPattern_neg_subset {F B : Finset I} {i : I} (hi : i∈F) (hB : i∉B) :
    (thresholdPattern F B : Set (ThresholdCube I))⊆(coordUp i)ᶜ := by
  intro z hz
  exact mem_iInter.mp (mem_iInter.mp hz.2 i) (Finset.mem_sdiff.mpr ⟨hi,hB⟩)

theorem subsetProfileRow_zero_off_mask (F : Finset I) (A : ThresholdMasks F)
    {i : I} (hi : i∈F) (hn : i∉A.val) :
    thresholdExperiment P i (thresholdPattern F A.val)=0 := by
  have h := congrArg (fun ν : Measure (ThresholdCube I)=>ν univ) (thresholdPattern_restrict_zero P F A.val hi hn)
  simpa [Measure.restrict_apply_univ] using h

theorem subsetProfileRow_on_mask (F : Finset I) (A : ThresholdMasks F) {i : I} (hi : i∈A.val) :
    thresholdExperiment P i (thresholdPattern F A.val)=experimentSubsetProfile P F A := by
  have hF := Finset.mem_powerset.mp A.property hi
  have h := congrArg (fun ν : Measure (ThresholdCube I)=>ν univ) (thresholdPattern_exact_carrier P F A ⟨i,hF⟩)
  simpa only [Measure.restrict_apply_univ,show i∈A.val from hi,ite_true,experimentSubsetProfile] using h

theorem thresholdPattern_restriction_inter {F H : Finset I} (hh : F⊆H)
    (A : ThresholdMasks F) (B : ThresholdMasks H) :
    (thresholdPattern H B.val : Set (ThresholdCube I)) ∩ thresholdPattern F A.val =
      if B.val∩F=A.val then thresholdPattern H B.val else ∅ := by
  have hFil (z : ThresholdCube I) :
      F.filter (fun j=>z j=true)=(H.filter (fun j=>z j=true))∩F := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_inter]
    exact ⟨fun h=>⟨⟨hh h.1,h.2⟩,h.1⟩,fun h=>⟨h.2,h.1.2⟩⟩
  split
  · rename_i hA
    apply inter_eq_left.mpr
    intro z hz
    rw [thresholdPattern_mem_iff B] at hz
    exact (thresholdPattern_mem_iff A z).mpr (by rw [hFil,hz,hA])
  · rename_i hA
    apply disjoint_iff_inter_eq_empty.mp
    refine disjoint_left.mpr (fun z hz₁ hz₂=>hA ?_)
    have h₁ := (thresholdPattern_mem_iff B z).mp hz₁
    have h₂ := (thresholdPattern_mem_iff A z).mp hz₂
    rwa [hFil,h₁] at h₂

theorem experimentSubsetProfile_pair (F : Finset I) {i j : I} (hi : i∈F) (hj : j∈F) :
    subsetProfilePairSum (experimentSubsetProfile P) F i j=(P i⊓P j) univ := by
  let ν := thresholdExperiment P i
  have hsum := thresholdPattern_sum_mass F (ν.restrict (coordUp j))
  have hE (A : ThresholdMasks F) : (ν.restrict (coordUp j)) (thresholdPattern F A.val)=
      if i∈A.val ∧ j∈A.val then experimentSubsetProfile P F A else 0 := by
    rw [Measure.restrict_apply (thresholdPattern_clopen F A.val).1.measurableSet]
    by_cases hA:j∈A.val
    · rw [inter_eq_left.mpr (thresholdPattern_pos_subset hA)]
      by_cases hI:i∈A.val
      · simpa [hI,hA] using subsetProfileRow_on_mask P F A hI
      · simpa [hI,hA] using subsetProfileRow_zero_off_mask P F A hi hI
    · have he : (thresholdPattern F A.val : Set (ThresholdCube I))∩coordUp j=∅ := by
        refine disjoint_iff_inter_eq_empty.mp ?_
        simpa only [compl_compl] using disjoint_compl_right_iff_subset.mpr (thresholdPattern_neg_subset hj hA)
      simp [he,hA]
  unfold subsetProfilePairSum
  simp_rw [hE,Measure.restrict_apply_univ] at hsum
  rw [hsum]
  have hN : ν.restrict (coordUp i)=ν := thresholdSublaw_on_coord P i MeasurableSet.univ
  have he : ν (coordUp j)=ν (coordUp j∩coordUp i) := by
    rw [← Measure.restrict_apply (coordUp_clopen j).1.measurableSet,hN]
  rw [he,← show cubeUpAll ({j} : Finset I)=coordUp j from by simp [cubeUpAll],
    ← cubeUpAll_insert,show ν=thresholdSublaw P i univ from rfl,
    thresholdSublaw_upAll P {i,j} (Finset.mem_insert_self i _) MeasurableSet.univ,stateMeet_pair P i j]

theorem experimentSubsetProfile_restrict (F H : Finset I) (hFH : F⊆H)
    (A : ThresholdMasks F) (hA : A.val.Nonempty) :
    experimentSubsetProfile P F A=subsetProfileRestrictionSum (experimentSubsetProfile P) F H A := by
  let i := hA.choose
  have hi : i∈A.val := hA.choose_spec
  have hFi : i∈F := Finset.mem_powerset.mp A.property hi
  let ν := thresholdExperiment P i
  have hsum := thresholdPattern_sum_mass H (ν.restrict (thresholdPattern F A.val))
  rw [Measure.restrict_apply_univ] at hsum
  rw [← subsetProfileRow_on_mask P F A hi]
  unfold subsetProfileRestrictionSum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro B _
  rw [Measure.restrict_apply (thresholdPattern_clopen H B.val).1.measurableSet,
    thresholdPattern_restriction_inter hFH A B]
  by_cases h : B.val∩F=A.val
  · rw [ite_eq_left h,ite_eq_left h]
    have hiB : i∈B.val := (Finset.mem_inter.mp (h.symm ▸ hi)).1
    exact subsetProfileRow_on_mask P H B hiB
  · simp [h]

theorem experimentSubsetProfile_coherent : CoherentSubsetProfile (experimentSubsetProfile P) := by
  refine ⟨?_,?_,?_,experimentSubsetProfile_restrict P⟩
  · intro F A
    unfold experimentSubsetProfile maskCarrier
    split
    · exact (Measure.restrict_le_self univ).trans_eq (thresholdExperiment_probability P _).measure_univ
    · simp
  · intro F A hA
    simp [experimentSubsetProfile,maskCarrier,hA]
  · intro F i hi
    rw [experimentSubsetProfile_pair P F hi hi,inf_idem,measure_univ]

theorem experimentSubsetProfile_for {d : I→I→ℝ}
    (hD : ∀ i j,experimentTV (P i) (P j)=d i j) : SubsetProfileFor d (experimentSubsetProfile P) := by
  refine ⟨experimentSubsetProfile_coherent P,?_⟩
  intro F i j hi hj
  rw [experimentSubsetProfile_pair P F hi hj]
  have h := hD i j
  rw [experimentTV_eq_overlapDistance,overlapDistance,measure_univ,ENNReal.toReal_one] at h
  have he : 1-d i j=((P i⊓P j) univ).toReal := by linarith
  rw [he,ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top (measure_ne_top (P i) _) ((show P i⊓P j≤P i from inf_le_left) univ)

#print axioms experimentSubsetProfile_for
end ProfileOfExperiment

section LocalProfileRealizability
variable {I : Type*} [DecidableEq I] [Nonempty I]
local instance localProfileCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

def localSubsetExperiment (H : Finset I) (w : LocalSubsetProfileWeights H) (i : I) :
    Measure (ThresholdCube I) :=
  if i∈H then finiteMaskAtomicLaw H w i else Measure.dirac (characteristicMaskPoint {i})

theorem localSubsetExperiment_probability {d : I→I→ℝ}
    {H : Finset I} {w : LocalSubsetProfileWeights H}
    (hd : ∀ i,d i i=0) (hw : FeasibleLocalSubsetProfile d H w) (i : I) :
    IsProbabilityMeasure (localSubsetExperiment H w i) := by
  unfold localSubsetExperiment
  split
  · rename_i hi
    refine ⟨?_⟩
    rw [finiteMaskAtomicLaw_mass]
    simpa only [and_self,hd i,sub_zero,ENNReal.ofReal_one] using hw.pair i i hi hi
  · infer_instance

theorem finiteMaskAtomicLaw_restrict_coord (H : Finset I) (w : LocalSubsetProfileWeights H) (i j : I) :
    (finiteMaskAtomicLaw H w i).restrict (coordUp j)=
      ∑ B : ThresholdMasks H,if i∈B.val ∧ j∈B.val then w B • Measure.dirac (characteristicMaskPoint B.val) else 0 := by
  rw [finiteMaskAtomicLaw,← Measure.sum_fintype,Measure.restrict_sum _ (coordUp_clopen j).1.measurableSet,
    Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro B _
  have hx : characteristicMaskPoint B.val∈coordUp j ↔ j∈B.val := by simp [characteristicMaskPoint,coordUp]
  classical
  by_cases hi:i∈B.val
  · rw [ite_eq_left hi,Measure.restrict_smul,restrict_dirac' (coordUp_clopen j).1.measurableSet]
    by_cases hj:j∈B.val <;> simp [hi,hj,hx]
  · simp [hi]

theorem finiteMaskAtomicLaw_coord_self (H : Finset I) (w : LocalSubsetProfileWeights H) (i : I) :
    (finiteMaskAtomicLaw H w i).restrict (coordUp i)=finiteMaskAtomicLaw H w i := by
  rw [finiteMaskAtomicLaw_restrict_coord,finiteMaskAtomicLaw]
  simp_rw [and_self]

theorem finiteMaskAtomicLaw_pair_overlap (H : Finset I) (w : LocalSubsetProfileWeights H) (i j : I) :
    (finiteMaskAtomicLaw H w i).restrict (coordUp j)=(finiteMaskAtomicLaw H w j).restrict (coordUp i) := by
  simp_rw [finiteMaskAtomicLaw_restrict_coord,and_comm]

theorem localSubsetExperiment_meet {d : I→I→ℝ}
    {H : Finset I} {w : LocalSubsetProfileWeights H}
    (hd : ∀ i,d i i=0) (hw : FeasibleLocalSubsetProfile d H w) {i j : I} (hi : i∈H) (hj : j∈H) :
    (localSubsetExperiment H w i⊓localSubsetExperiment H w j) univ=ENNReal.ofReal (1-d i j) := by
  letI (k : I) := localSubsetExperiment_probability hd hw k
  let p := localSubsetExperiment H w
  have hC (k) (hk : k∈H) : (p k).restrict (coordUp k)=p k := by
    unfold p localSubsetExperiment
    rw [ite_eq_left hk,finiteMaskAtomicLaw_coord_self]
  have hO : (p i).restrict (coordUp j)=(p j).restrict (coordUp i) := by
    unfold p localSubsetExperiment
    rw [ite_eq_left hi,ite_eq_left hj,finiteMaskAtomicLaw_pair_overlap]
  have hMeet : p i⊓p j=(p i).restrict (coordUp j) := by
    let m := p i⊓p j
    letI : IsFiniteMeasure m := isFiniteMeasure_of_le _ (show m≤p j from inf_le_right)
    have hz := congrArg (fun ν : Measure (ThresholdCube I)=>ν (coordUp j)ᶜ) (hC j hj)
    rw [Measure.restrict_apply (coordUp_clopen j).1.measurableSet.compl,compl_inter_self,measure_empty] at hz
    have hmZ : m (coordUp j)ᶜ=0 := measure_mono_null (by rfl) (show m (coordUp j)ᶜ=0 from
      le_antisymm (((show m≤p j from inf_le_right) _).trans hz.symm.le) (by positivity))
    have he : m.restrict (coordUp j)=m := by
      apply Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self
      rw [Measure.restrict_apply_univ,← measure_add_measure_compl (coordUp_clopen j).1.measurableSet,hmZ,add_zero]
    apply le_antisymm
    · exact he.symm.le.trans (Measure.restrict_mono Subset.rfl inf_le_left)
    · exact le_inf Measure.restrict_le_self (hO.le.trans Measure.restrict_le_self)
  rw [hMeet]
  unfold p localSubsetExperiment
  rw [ite_eq_left hi,finiteMaskAtomicLaw_restrict_coord,Measure.finsetSum_apply]
  have h : (∑ B : ThresholdMasks H,
      (if i∈B.val ∧ j∈B.val then w B • Measure.dirac (characteristicMaskPoint B.val) else 0 :
      Measure (ThresholdCube I)) univ)
      =∑ B : ThresholdMasks H,if i∈B.val ∧ j∈B.val then w B else 0 := by
    apply Finset.sum_congr rfl
    intro B _
    split <;> simp [Measure.smul_apply]
  exact h.trans (hw.pair i j hi hj)

#print axioms localSubsetExperiment_meet
end LocalProfileRealizability

section CompactProfiles
variable {I : Type*} [DecidableEq I] [Nonempty I]
local instance compactProfileCubeBorel : MeasurableSpace (ThresholdCube I) := borel _

theorem continuous_subsetProfileWeight (F : Finset I) (A : ThresholdMasks F) :
    Continuous (fun w : SubsetProfileWeights I=>w F A) :=
  (continuous_apply A).comp (continuous_apply F)

theorem continuous_subsetProfilePairSum (F : Finset I) (i j : I) :
    Continuous (fun w : SubsetProfileWeights I=>subsetProfilePairSum w F i j) := by
  unfold subsetProfilePairSum
  apply continuous_finsetSum _ (fun A _=>?_ )
  by_cases h:i∈A.val ∧ j∈A.val
  · simpa only [ite_eq_left h] using continuous_subsetProfileWeight F A
  · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : SubsetProfileWeights I=>(0:ℝ≥0∞)))

theorem continuous_subsetProfileRestrictionSum (F H : Finset I) (A : ThresholdMasks F) :
    Continuous (fun w : SubsetProfileWeights I=>subsetProfileRestrictionSum w F H A) := by
  unfold subsetProfileRestrictionSum
  apply continuous_finsetSum _ (fun B _=>?_ )
  by_cases h:B.val∩F=A.val
  · simpa only [ite_eq_left h] using continuous_subsetProfileWeight H B
  · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : SubsetProfileWeights I=>(0:ℝ≥0∞)))

theorem coherentSubsetProfile_isClosed :
    IsClosed {w : SubsetProfileWeights I | CoherentSubsetProfile w} := by
  have hEq : {w : SubsetProfileWeights I | CoherentSubsetProfile w} =
    ((⋂ F, ⋂ A : ThresholdMasks F,{w : SubsetProfileWeights I | w F A≤1}) ∩
      (⋂ F, ⋂ A : ThresholdMasks F, ⋂ _ : A.val=∅,{w : SubsetProfileWeights I | w F A=0})) ∩
    ((⋂ F, ⋂ i : I, ⋂ _ : i∈F,{w : SubsetProfileWeights I | subsetProfilePairSum w F i i=1}) ∩
      (⋂ F, ⋂ H, ⋂ _ : F⊆H, ⋂ A : ThresholdMasks F, ⋂ _ : A.val.Nonempty,
        {w : SubsetProfileWeights I | w F A=subsetProfileRestrictionSum w F H A})) := by
    ext w
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact ⟨fun h=>⟨⟨h.bound,h.empty⟩,⟨h.one,h.restrict⟩⟩,
      fun h=>⟨h.1.1,h.1.2,h.2.1,h.2.2⟩⟩
  rw [hEq]
  refine (IsClosed.inter ?_ ?_).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter (fun F=>isClosed_iInter (fun A=>
      isClosed_le (continuous_subsetProfileWeight F A) continuous_const))
  · exact isClosed_iInter (fun F=>isClosed_iInter (fun A=>isClosed_iInter (fun _=>
      isClosed_eq (continuous_subsetProfileWeight F A) continuous_const)))
  · exact isClosed_iInter (fun F=>isClosed_iInter (fun i=>isClosed_iInter (fun _=>
      isClosed_eq (continuous_subsetProfilePairSum F i i) continuous_const)))
  · exact isClosed_iInter (fun F=>isClosed_iInter (fun H=>isClosed_iInter (fun _=>
      isClosed_iInter (fun A=>isClosed_iInter (fun _=>
        isClosed_eq (continuous_subsetProfileWeight F A) (continuous_subsetProfileRestrictionSum F H A))))))

theorem subsetProfileFor_isCompact (d : I→I→ℝ) :
    IsCompact {w : SubsetProfileWeights I | SubsetProfileFor d w} := by
  suffices IsClosed {w : SubsetProfileWeights I | SubsetProfileFor d w} from this.isCompact
  have he : {w : SubsetProfileWeights I | SubsetProfileFor d w} =
    {w : SubsetProfileWeights I | CoherentSubsetProfile w} ∩
      ⋂ F, ⋂ i : I, ⋂ j : I, ⋂ _ : i∈F, ⋂ _ : j∈F,
        {w : SubsetProfileWeights I | subsetProfilePairSum w F i j=ENNReal.ofReal (1-d i j)} := by
    ext w
    simp [SubsetProfileFor]
  rw [he]
  refine (coherentSubsetProfile_isClosed (I := I)).inter ?_
  exact isClosed_iInter (fun F=>isClosed_iInter (fun i=>isClosed_iInter (fun j=>isClosed_iInter (fun _=>
    isClosed_iInter (fun _=>isClosed_eq (continuous_subsetProfilePairSum F i j) continuous_const)))))

theorem finite_local_profiles_extend (d : I→I→ℝ) (hd : ∀ i,d i i=0)
    (hl : ∀ H : Finset I, ∃ v : LocalSubsetProfileWeights H, FeasibleLocalSubsetProfile d H v) :
    ∃ w : SubsetProfileWeights I,SubsetProfileFor d w := by
  let S (H : Finset I) := {w : SubsetProfileWeights I | CoherentSubsetProfile w ∧
    ∀ F : Finset I, F⊆H→∀ i j,i∈F→j∈F→subsetProfilePairSum w F i j=ENNReal.ofReal (1-d i j)}
  have hClosed (H : Finset I) : IsClosed (S H) := by
    have he : S H =
      {w : SubsetProfileWeights I | CoherentSubsetProfile w} ∩
      ⋂ F, ⋂ _ : F⊆H, ⋂ i : I, ⋂ j : I, ⋂ _ : i∈F, ⋂ _ : j∈F,
        {w : SubsetProfileWeights I | subsetProfilePairSum w F i j=ENNReal.ofReal (1-d i j)} := by
      ext w
      simp [S]
    rw [he]
    refine (coherentSubsetProfile_isClosed (I := I)).inter ?_
    exact isClosed_iInter (fun F=>isClosed_iInter (fun _=>isClosed_iInter (fun i=>isClosed_iInter (fun j=>
      isClosed_iInter (fun _=>isClosed_iInter (fun _=>
        isClosed_eq (continuous_subsetProfilePairSum F i j) continuous_const))))))
  have hNon (H : Finset I) : (S H).Nonempty := by
    obtain ⟨v,hv⟩ := hl H
    let P := localSubsetExperiment H v
    letI (i : I) := localSubsetExperiment_probability hd hv i
    refine ⟨experimentSubsetProfile P,experimentSubsetProfile_coherent P,?_⟩
    intro F hF i j hi hj
    exact (experimentSubsetProfile_pair P F hi hj).trans (localSubsetExperiment_meet hd hv (hF hi) (hF hj))
  have hDir : Directed (·≥·) S := by
    intro H K
    refine ⟨H∪K,?_,?_⟩
    · exact fun w hw=>⟨hw.1,fun F hF=>hw.2 F (hF.trans Finset.subset_union_left)⟩
    · exact fun w hw=>⟨hw.1,fun F hF=>hw.2 F (hF.trans Finset.subset_union_right)⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hDir hNon
    (fun H=>(hClosed H).isCompact) hClosed
  refine ⟨w,(mem_iInter.mp hw ∅).1,?_⟩
  intro F i j hi hj
  exact (mem_iInter.mp hw F).2 F Finset.Subset.rfl i j hi hj

#print axioms finite_local_profiles_extend
end CompactProfiles

section IntrinsicProfileComparison
variable {I X Y Z : Type*} [DecidableEq I] [Nonempty I]
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
local instance cmpProfileCubeBorel : MeasurableSpace (ThresholdCube I) := borel _

def RealizesExperimentMetric (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)] (d : I→I→ℝ) : Prop :=
  ∀ i j,experimentTV (P i) (P j)=d i j

theorem experimentSubsetProfile_full (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]
    (F : Finset I) (hF : F.Nonempty) :
    experimentSubsetProfile P F (fullMask F)=stateMeet P F hF univ := by
  let i := hF.choose
  have hi : i∈F := hF.choose_spec
  rw [← subsetProfileRow_on_mask P F (fullMask F) (i := i) hi]
  change thresholdExperiment P i (thresholdPattern F F)=_
  rw [thresholdPattern_full]
  exact thresholdSublaw_upAll P F hi MeasurableSet.univ

theorem finiteMeetMasses_iff_subsetProfile (P : I→Measure X) (Q : I→Measure Y)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)] :
    (∀ F (hF : F.Nonempty),stateMeet P F hF univ=stateMeet Q F hF univ) ↔
      experimentSubsetProfile P=experimentSubsetProfile Q := by
  constructor
  · intro h
    have e := thresholdExperiment_same_of_profile P Q h
    funext F A
    by_cases hA:A.val.Nonempty
    · obtain ⟨i,hi⟩ := hA
      rw [← subsetProfileRow_on_mask P F A hi,← subsetProfileRow_on_mask Q F A hi,e]
    · have he : A.val=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      rw [(experimentSubsetProfile_coherent P).empty F A he,(experimentSubsetProfile_coherent Q).empty F A he]
  · intro h F hF
    rw [← experimentSubsetProfile_full P F hF,← experimentSubsetProfile_full Q F hF,h]

theorem subsetProfile_preserved_by_fixed_metric_comparison
    (P : I→Measure X) (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    {d : I→I→ℝ} (hp : RealizesExperimentMetric P d) (hq : RealizesExperimentMetric Q d)
    (h : ExperimentLE P Q) : experimentSubsetProfile P=experimentSubsetProfile Q := by
  apply (finiteMeetMasses_iff_subsetProfile P Q).mp
  apply experimentLE_finite_meet_mass h
  intro i j
  rw [← experimentTV_eq_overlapDistance,← experimentTV_eq_overlapDistance,hp i j,hq i j]

theorem subsetProfileExperiment_exact (w : SubsetProfileWeights I) (hw : CoherentSubsetProfile w) :
    experimentSubsetProfile (subsetProfileExperiment w hw)=w := by
  funext F A
  by_cases hA:A.val.Nonempty
  · obtain ⟨i,hi⟩ := hA
    rw [← subsetProfileRow_on_mask (subsetProfileExperiment w hw) F A hi,
      ← subsetProfileExperiment_eq_threshold w hw]
    exact subsetProfileExperiment_pattern w hw F A hi
  · have he : A.val=∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    rw [(experimentSubsetProfile_coherent (subsetProfileExperiment w hw)).empty F A he,hw.empty F A he]

theorem subsetProfileExperiment_realizes {d : I→I→ℝ} (hDom : ∀ i j,d i j≤1)
    (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) :
    RealizesExperimentMetric (subsetProfileExperiment w hw.1) d := by
  intro i j
  let P := subsetProfileExperiment w hw.1
  have he := experimentSubsetProfile_pair P ({i,j}:Finset I)
    (Finset.mem_insert_self i _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  rw [show experimentSubsetProfile P=w from subsetProfileExperiment_exact w hw.1,hw.2 _ i j
    (Finset.mem_insert_self i _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))] at he
  rw [experimentTV_eq_overlapDistance,overlapDistance,measure_univ,ENNReal.toReal_one,← he,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hDom i j)),sub_sub_cancel]

theorem canonical_profile_is_greatest (w : SubsetProfileWeights I) (hw : CoherentSubsetProfile w)
    (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]
    (h : experimentSubsetProfile P=w) :
    ExperimentLE P (subsetProfileExperiment w hw) := by
  let T := subsetProfileExperiment w hw
  have he : experimentSubsetProfile T=experimentSubsetProfile P :=
    (subsetProfileExperiment_exact w hw).trans h.symm
  have he' := (finiteMeetMasses_iff_subsetProfile T P).mpr he
  have e₁ : T=thresholdExperiment T := subsetProfileExperiment_eq_threshold w hw
  have e₂ := thresholdExperiment_same_of_profile T P he'
  exact (signedThresholdChannel_transport P T (e₁.trans e₂)).exists

theorem comparable_common_bounds_preserve_profile
    (P : I→Measure X) (Q : I→Measure Y) (R : I→Measure Z)
    [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)] [∀ i,IsProbabilityMeasure (R i)]
    {d : I→I→ℝ} (hp : RealizesExperimentMetric P d) (hq : RealizesExperimentMetric Q d)
    (hr : RealizesExperimentMetric R d)
    (h : (ExperimentLE P R ∧ ExperimentLE Q R) ∨ (ExperimentLE R P ∧ ExperimentLE R Q)) :
    experimentSubsetProfile P=experimentSubsetProfile Q := by
  rcases h with ⟨hPR,hQR⟩ | ⟨hRP,hRQ⟩
  · exact (subsetProfile_preserved_by_fixed_metric_comparison P R hp hr hPR).trans
      (subsetProfile_preserved_by_fixed_metric_comparison Q R hq hr hQR).symm
  · exact (subsetProfile_preserved_by_fixed_metric_comparison R P hr hp hRP).symm.trans
      (subsetProfile_preserved_by_fixed_metric_comparison R Q hr hq hRQ)

theorem equal_profile_has_canonical_common_upper
    (P : I→Measure X) (Q : I→Measure Y) [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    {d : I→I→ℝ} (hp : RealizesExperimentMetric P d) (hDom : ∀ i j,d i j≤1)
    (h : experimentSubsetProfile P=experimentSubsetProfile Q) :
    let w := experimentSubsetProfile P
    let hw := experimentSubsetProfile_coherent P
    RealizesExperimentMetric (subsetProfileExperiment w hw) d ∧
       ExperimentLE P (subsetProfileExperiment w hw) ∧ ExperimentLE Q (subsetProfileExperiment w hw) :=
  ⟨subsetProfileExperiment_realizes hDom _ (experimentSubsetProfile_for P hp),
    canonical_profile_is_greatest _ _ P rfl,canonical_profile_is_greatest _ _ Q h.symm⟩

#print axioms comparable_common_bounds_preserve_profile
#print axioms canonical_profile_is_greatest
end IntrinsicProfileComparison

section ActualMetricComponents
universe u
variable {I : Type u} [DecidableEq I] [Nonempty I]
local instance objectProfileCubeBorel : MeasurableSpace (ThresholdCube I) := borel _

/-- Realizations with outcome spaces in one common universe. The theorems
comparing any specified realizations above are separately heterogeneous in
the three outcome universes. -/
structure ExperimentAtMetric (d : I→I→ℝ) where
  Outcome : Type u
  measurable : MeasurableSpace Outcome
  law : I→@Measure Outcome measurable
  probability : ∀ i,@IsProbabilityMeasure Outcome measurable (law i)
  distance :
    letI := measurable
    letI := probability
    RealizesExperimentMetric law d

def ExperimentAtMetric.profile {d : I→I→ℝ} (a : ExperimentAtMetric d) : SubsetProfileWeights I :=
  letI := a.measurable
  letI := a.probability
  experimentSubsetProfile a.law

theorem ExperimentAtMetric.profile_valid {d : I→I→ℝ} (a : ExperimentAtMetric d) :
    SubsetProfileFor d a.profile := by
  letI := a.measurable
  letI := a.probability
  exact experimentSubsetProfile_for a.law a.distance

def ExperimentAtMetric.below {d : I→I→ℝ} (a b : ExperimentAtMetric d) : Prop :=
  letI := a.measurable
  letI := b.measurable
  letI := a.probability
  letI := b.probability
  ExperimentLE a.law b.law

theorem ExperimentAtMetric.below_preserves {d : I→I→ℝ} {a b : ExperimentAtMetric d}
    (h : a.below b) : a.profile=b.profile := by
  letI := a.measurable
  letI := b.measurable
  letI := a.probability
  letI := b.probability
  exact subsetProfile_preserved_by_fixed_metric_comparison a.law b.law a.distance b.distance h

noncomputable def canonicalMetricRealization (d : I→I→ℝ) (hDom : ∀ i j,d i j≤1)
    (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) : ExperimentAtMetric d where
  Outcome := ThresholdCube I
  measurable := borel _
  law := subsetProfileExperiment w hw.1
  probability := fun i=>subsetProfileExperiment_probability w hw.1 i
  distance := subsetProfileExperiment_realizes hDom w hw

theorem canonicalMetricRealization_profile (d : I→I→ℝ) (hDom : ∀ i j,d i j≤1)
    (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) :
    (canonicalMetricRealization d hDom w hw).profile=w :=
  subsetProfileExperiment_exact w hw.1

theorem canonicalMetricRealization_greatest {d : I→I→ℝ} (hDom : ∀ i j,d i j≤1)
    (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w) (a : ExperimentAtMetric d)
    (h : a.profile=w) : a.below (canonicalMetricRealization d hDom w hw) := by
  letI := a.measurable
  letI := a.probability
  exact canonical_profile_is_greatest w hw.1 a.law h

def metricComparabilitySetoid (d : I→I→ℝ) : Setoid (ExperimentAtMetric d) where
  r := Relation.EqvGen ExperimentAtMetric.below
  iseqv := ⟨Relation.EqvGen.refl,fun h=>Relation.EqvGen.symm _ _ h,fun h k=>Relation.EqvGen.trans _ _ _ h k⟩

theorem metricComparability_iff_profile {d : I→I→ℝ} (hDom : ∀ i j,d i j≤1)
    (a b : ExperimentAtMetric d) :
    (metricComparabilitySetoid d).r a b ↔ a.profile=b.profile := by
  constructor
  · intro h
    change Relation.EqvGen ExperimentAtMetric.below a b at h
    induction h with
    | rel a b h => exact ExperimentAtMetric.below_preserves h
    | refl a => rfl
    | symm a b h ih => exact ih.symm
    | trans a b c h k ih ih' => exact ih.trans ih'
  · intro h
    let c := canonicalMetricRealization d hDom a.profile a.profile_valid
    exact Relation.EqvGen.trans a c b
      (Relation.EqvGen.rel a c (canonicalMetricRealization_greatest hDom _ _ a rfl))
      (Relation.EqvGen.symm b c (Relation.EqvGen.rel b c
        (canonicalMetricRealization_greatest hDom _ _ b h.symm)))

noncomputable def metricComponentProfileMap (d : I→I→ℝ) (hDom : ∀ i j,d i j≤1) :
    Quotient (metricComparabilitySetoid d)→{w : SubsetProfileWeights I // SubsetProfileFor d w} :=
  Quotient.lift (fun a : ExperimentAtMetric d=>⟨a.profile,a.profile_valid⟩)
    (fun a b h=>Subtype.ext ((metricComparability_iff_profile hDom a b).mp h))

noncomputable def metricComponents_equiv_profiles (d : I→I→ℝ) (hDom : ∀ i j,d i j≤1) :
    Quotient (metricComparabilitySetoid d)≃{w : SubsetProfileWeights I // SubsetProfileFor d w} := by
  apply Equiv.ofBijective (metricComponentProfileMap d hDom)
  constructor
  · intro a b
    induction a,b using Quotient.inductionOn₂ with
    | _ a b =>
      intro h
      apply Quotient.sound
      exact (metricComparability_iff_profile hDom a b).mpr
        (congrArg (fun w : {w : SubsetProfileWeights I // SubsetProfileFor d w}=>w.val) h)
  · intro w
    refine ⟨Quotient.mk _ (canonicalMetricRealization d hDom w.val w.property),Subtype.ext ?_⟩
    exact canonicalMetricRealization_profile d hDom w.val w.property

theorem greatest_in_component_equivalent_to_canonical {d : I→I→ℝ} (hDom : ∀ i j,d i j≤1)
    (w : SubsetProfileWeights I) (hw : SubsetProfileFor d w)
    (b : ExperimentAtMetric d) (hb : b.profile=w)
    (hG : ∀ a : ExperimentAtMetric d,a.profile=w→a.below b) :
    b.below (canonicalMetricRealization d hDom w hw) ∧
      (canonicalMetricRealization d hDom w hw).below b :=
  ⟨canonicalMetricRealization_greatest hDom w hw b hb,
    hG _ (canonicalMetricRealization_profile d hDom w hw)⟩

theorem greatest_metric_realization_iff_unique_profile {d : I→I→ℝ} (hDom : ∀ i j,d i j≤1) :
    (∃ b : ExperimentAtMetric d,∀ a : ExperimentAtMetric d,a.below b) ↔
    ∃! w : SubsetProfileWeights I,SubsetProfileFor d w := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b.profile,b.profile_valid,?_⟩
    intro w hw
    rw [← canonicalMetricRealization_profile d hDom w hw]
    exact ExperimentAtMetric.below_preserves (hb _)
  · rintro ⟨w,hw,hu⟩
    exact ⟨canonicalMetricRealization d hDom w hw,fun a=>
      canonicalMetricRealization_greatest hDom w hw a (hu a.profile a.profile_valid)⟩

theorem metric_realizable_iff_finite_subsets (d : I→I→ℝ) (hd : ∀ i,d i i=0) (hDom : ∀ i j,d i j≤1) :
    (Nonempty (ExperimentAtMetric d)) ↔
      ∀ (F : Finset I),F.Nonempty → ∃ w : LocalSubsetProfileWeights F,FeasibleLocalSubsetProfile d F w := by
  constructor
  · rintro ⟨a⟩ F hF
    have h := a.profile_valid
    exact ⟨a.profile F,⟨h.1.bound F,h.1.empty F,h.2 F⟩⟩
  · intro h
    have h' (F : Finset I) : ∃ w : LocalSubsetProfileWeights F,FeasibleLocalSubsetProfile d F w := by
      by_cases hF:F.Nonempty
      · exact h F hF
      · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hF
        exact ⟨fun _=>0,⟨by simp,by simp,by simp⟩⟩
    obtain ⟨w,hw⟩ := finite_local_profiles_extend d hd h'
    exact ⟨canonicalMetricRealization d hDom w hw⟩


theorem arbitrary_measurable_metric_realization_implies_local
    {X : Type*} [MeasurableSpace X] (P : I→Measure X) [∀ i,IsProbabilityMeasure (P i)]
    {d : I→I→ℝ} (h : RealizesExperimentMetric P d) (F : Finset I) :
    ∃ w : LocalSubsetProfileWeights F,FeasibleLocalSubsetProfile d F w := by
  have hw := experimentSubsetProfile_for P h
  exact ⟨experimentSubsetProfile P F,⟨hw.1.bound F,hw.1.empty F,hw.2 F⟩⟩

theorem fixedMetric_common_bound_same_profile {d : I→I→ℝ} (a b c : ExperimentAtMetric d)
    (h : (a.below c ∧ b.below c) ∨ (c.below a ∧ c.below b)) :
    a.profile=b.profile := by
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact (ExperimentAtMetric.below_preserves ha).trans (ExperimentAtMetric.below_preserves hb).symm
  · exact (ExperimentAtMetric.below_preserves ha).symm.trans (ExperimentAtMetric.below_preserves hb)

/-- Theorem 12.2.1: local feasibility, the actual finite-zigzag comparison
quotient, its exact profile coordinates, and the greatest-member test. -/
theorem printed_intrinsic_metric_classification (d : I→I→ℝ)
    (hd : ∀ i,d i i=0) (_hdSymm : ∀ i j,d i j=d j i) (_hdZero : ∀ i j,0≤d i j)
    (hDom : ∀ i j,d i j≤1) :
    ((Nonempty (ExperimentAtMetric d)) ↔
      ∀ F : Finset I,F.Nonempty → ∃ w : LocalSubsetProfileWeights F,FeasibleLocalSubsetProfile d F w) ∧
    (∀ a b : ExperimentAtMetric d,(metricComparabilitySetoid d).r a b ↔ a.profile=b.profile) ∧
    Nonempty (Quotient (metricComparabilitySetoid d)≃{w : SubsetProfileWeights I // SubsetProfileFor d w}) ∧
    (∀ w : SubsetProfileWeights I,∀ hw : SubsetProfileFor d w,
      (canonicalMetricRealization d hDom w hw).profile=w ∧
      (∀ a : ExperimentAtMetric d,a.profile=w → a.below (canonicalMetricRealization d hDom w hw)) ∧
      ∀ b : ExperimentAtMetric d,b.profile=w → (∀ a : ExperimentAtMetric d,a.profile=w → a.below b) →
        b.below (canonicalMetricRealization d hDom w hw) ∧ (canonicalMetricRealization d hDom w hw).below b) ∧
    ((∃ b : ExperimentAtMetric d,∀ a : ExperimentAtMetric d,a.below b) ↔
      ∃! w : SubsetProfileWeights I,SubsetProfileFor d w) ∧
    (∀ a b c : ExperimentAtMetric d,
      (a.below c ∧ b.below c) ∨ (c.below a ∧ c.below b) → a.profile=b.profile) :=
  ⟨metric_realizable_iff_finite_subsets d hd hDom,metricComparability_iff_profile hDom,
    ⟨metricComponents_equiv_profiles d hDom⟩,fun w hw=>
      ⟨canonicalMetricRealization_profile d hDom w hw,canonicalMetricRealization_greatest hDom w hw,
        greatest_in_component_equivalent_to_canonical hDom w hw⟩,
    greatest_metric_realization_iff_unique_profile hDom,fixedMetric_common_bound_same_profile⟩

#print axioms arbitrary_measurable_metric_realization_implies_local
#print axioms printed_intrinsic_metric_classification
end ActualMetricComponents
end
end InvariantsAndUniversality.MeasureGeometry
