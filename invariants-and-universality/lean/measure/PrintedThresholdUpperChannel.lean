
module
public import LiftFamilyWeights
import all LiftFamilyWeights
public import MinimaxRecovery
import all MinimaxRecovery
import all MetricDecoding
public import Mathlib.MeasureTheory.Measure.SubFinite
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MeasureSigmaJoin
public import OrdinaryJoin
public section
open MeasureTheory Set Filter Function
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 700000

section FiniteDensityOverlap
variable {S I : Type*} [MeasurableSpace S]

theorem finite_density_comparison {m : Measure S} [SigmaFinite m]
    {f g : S→ℝ≥0∞} (hf : Measurable f) (h : m.withDensity f≤m.withDensity g) :
    f≤ᵐ[m] g := by
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
  intro E hE _
  rw [← withDensity_apply _ hE,← withDensity_apply _ hE]
  exact h E

theorem finite_rnDeriv_mono_of_ac {m a b : Measure S} [IsFiniteMeasure m]
    [IsFiniteMeasure a] [IsFiniteMeasure b] (ha : a≪m) (hb : b≪m) (h : a≤b) :
    a.rnDeriv m≤ᵐ[m] b.rnDeriv m := by
  apply finite_density_comparison (Measure.measurable_rnDeriv _ _)
  rwa [Measure.withDensity_rnDeriv_eq _ _ ha,Measure.withDensity_rnDeriv_eq _ _ hb]

theorem finite_density_meet {m a b : Measure S} [IsFiniteMeasure m]
    [IsFiniteMeasure a] [IsFiniteMeasure b] (ha : a≪m) (hb : b≪m) :
    a⊓b=m.withDensity (fun x => min (a.rnDeriv m x) (b.rnDeriv m x)) := by
  apply le_antisymm
  · let c := a⊓b
    have hc : c≪m := (Measure.absolutelyContinuous_of_le inf_le_left).trans ha
    letI : IsFiniteMeasure c := isFiniteMeasure_of_le _ (show c≤a from inf_le_left)
    change c≤_
    rw [← Measure.withDensity_rnDeriv_eq c m hc]
    exact withDensity_mono
      (((finite_rnDeriv_mono_of_ac hc ha inf_le_left).and (finite_rnDeriv_mono_of_ac hc hb inf_le_right)).mono
        (fun _ h => le_min h.1 h.2))
  · apply le_inf
    · exact (withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)).trans_eq
        (Measure.withDensity_rnDeriv_eq _ _ ha)
    · exact (withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)).trans_eq
        (Measure.withDensity_rnDeriv_eq _ _ hb)

def stateMeet (P : I→Measure S) (A : Finset I) (hA : A.Nonempty) : Measure S := A.inf' hA P

def finiteProfileReference (P : I→Measure S) (A : Finset I) : Measure S := ∑ i∈A,P i

theorem finiteProfileReference_dominates (P : I→Measure S) (A : Finset I) {i : I} (hi : i∈A) :
    P i≤finiteProfileReference P A := Finset.single_le_sum (fun _ _ => bot_le) hi

noncomputable instance (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (A : Finset I) :
    IsFiniteMeasure (finiteProfileReference P A) := inferInstanceAs (IsFiniteMeasure (∑ i∈A,P i))

theorem stateMeet_le (P : I→Measure S) (A : Finset I) (hA : A.Nonempty) {i : I} (hi : i∈A) :
    stateMeet P A hA ≤ P i := Finset.inf'_le P hi

theorem stateMeet_greatest (P : I→Measure S) (A : Finset I) (hA : A.Nonempty)
    {a : Measure S} (ha : ∀ i∈A,a≤P i) : a≤stateMeet P A hA := (Finset.le_inf'_iff hA P).mpr ha

instance (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (A : Finset I) (hA : A.Nonempty) :
    IsFiniteMeasure (stateMeet P A hA) :=
  isFiniteMeasure_of_le _ (stateMeet_le P A hA hA.choose_spec)

def finiteDensityMeet (m : Measure S) (P : I→Measure S) (A : Finset I) (hA : A.Nonempty) (x : S) : ℝ≥0∞ :=
  A.inf' hA (fun i => (P i).rnDeriv m x)

theorem finiteDensityMeet_measurable (m : Measure S) (P : I→Measure S) (A : Finset I) (hA : A.Nonempty) :
    Measurable (finiteDensityMeet m P A hA) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hA).elim
  | @insert j F hj ih =>
    by_cases hF : F.Nonempty
    · have he : finiteDensityMeet m P (insert j F) hA =
          (fun x => min ((P j).rnDeriv m x) (finiteDensityMeet m P F hF x)) := by
        funext x
        exact Finset.inf'_insert hF _
      rw [he]
      exact (Measure.measurable_rnDeriv _ _).min (ih hF)
    · have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      subst F
      have he : finiteDensityMeet m P (insert j ∅) hA = (P j).rnDeriv m := by
        funext x
        simp [finiteDensityMeet]
      rw [he]
      exact Measure.measurable_rnDeriv _ _

theorem stateMeet_withDensity (m : Measure S) [IsFiniteMeasure m] (P : I→Measure S)
    [∀ i,IsFiniteMeasure (P i)] (A : Finset I) (hA : A.Nonempty) (hM : ∀ i∈A,P i≪m) :
    stateMeet P A hA=m.withDensity (finiteDensityMeet m P A hA) := by
  let c := stateMeet P A hA
  have hc : c≪m := (Measure.absolutelyContinuous_of_le (stateMeet_le P A hA hA.choose_spec)).trans
    (hM hA.choose hA.choose_spec)
  apply le_antisymm
  · change c≤_
    rw [← Measure.withDensity_rnDeriv_eq c m hc]
    apply withDensity_mono
    have he : ∀ᵐ x ∂m, ∀ i : A,c.rnDeriv m x≤(P i.1).rnDeriv m x := ae_all_iff.mpr
      (fun i => finite_rnDeriv_mono_of_ac hc (hM i.1 i.2) (stateMeet_le P A hA i.2))
    exact he.mono fun x hx => (Finset.le_inf'_iff hA (fun i => (P i).rnDeriv m x)).mpr (fun i hi => hx ⟨i,hi⟩)
  · apply stateMeet_greatest P A hA
    intro i hi
    exact (withDensity_mono (Eventually.of_forall fun _ => Finset.inf'_le _ hi)).trans_eq
      (Measure.withDensity_rnDeriv_eq _ _ (hM i hi))

theorem withDensity_finite_sum (m : Measure S) (A : Finset I) (f : I→S→ℝ≥0∞)
    (hf : ∀ i∈A,Measurable (f i)) :
    m.withDensity (∑ i∈A,f i)=∑ i∈A,m.withDensity (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert j F hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,withDensity_add_left (hf j (Finset.mem_insert_self _ _)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem finiteStateResidual_le_sum (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (A : Finset I) (hA : A.Nonempty) {j : I} (hj : j∈A) :
    P j-stateMeet P A hA ≤ ∑ i∈A,(P j-(P j⊓P i)) := by
  let m := finiteProfileReference P A
  let f (i : I) := (P i).rnDeriv m
  have hf (i : I) : Measurable (f i) := Measure.measurable_rnDeriv _ _
  have hAC (i) (hi : i∈A) : P i≪m := Measure.absolutelyContinuous_of_le (finiteProfileReference_dominates P A hi)
  have hRep (i) (hi : i∈A) : m.withDensity (f i)=P i := Measure.withDensity_rnDeriv_eq _ _ (hAC i hi)
  let g := finiteDensityMeet m P A hA
  have hg := finiteDensityMeet_measurable m P A hA
  have hMd : m.withDensity g=stateMeet P A hA := (stateMeet_withDensity m P A hA hAC).symm
  have hPairRep (i) (hi : i∈A) :
      m.withDensity (fun x => min (f j x) (f i x))=P j⊓P i := (finite_density_meet (hAC j hj) (hAC i hi)).symm
  have hResidual (i) (hi : i∈A) :
      m.withDensity (fun x => (f j x)-(min (f j x) (f i x)))=P j-(P j⊓P i) := by
    letI : IsFiniteMeasure (m.withDensity (fun x => min (f j x) (f i x))) :=
      (hPairRep i hi).symm ▸ isFiniteMeasure_of_le _ (show P j⊓P i≤P j from inf_le_left)
    rw [show (fun x => f j x-min (f j x) (f i x))=f j-(fun x => min (f j x) (f i x)) from rfl,
      Measure.withDensity_sub (hf j) ((hf j).min (hf i)),hRep j hj,hPairRep i hi]
  have hF : ∀ᵐ x ∂m, (f j-g) x≤(∑ i∈A,(fun x => f j x-min (f j x) (f i x))) x := by
    apply Eventually.of_forall
    intro x
    obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_inf' hA (fun i => f i x)
    have hkJ : f k x ≤ f j x := he.symm.trans_le (Finset.inf'_le _ hj)
    change f j x-g x≤_
    rw [show g x=f k x from he,Finset.sum_apply,← min_eq_right hkJ]
    exact Finset.single_le_sum (f := fun i => f j x-min (f j x) (f i x)) (fun _ _ => by positivity) hk
  have hD := withDensity_mono hF
  have hD' : m.withDensity (f j-g) ≤ ∑ i∈A,m.withDensity (fun x => f j x-min (f j x) (f i x)) :=
    hD.trans_eq (withDensity_finite_sum m A _ (fun i _ => (hf j).sub ((hf j).min (hf i))))
  have he₂ : m.withDensity (f j-g)=P j-stateMeet P A hA := by
    letI : IsFiniteMeasure (m.withDensity g) := hMd.symm ▸ inferInstance
    rw [Measure.withDensity_sub (hf j) hg,hRep j hj,hMd]
  rw [he₂] at hD'
  exact hD'.trans_eq (Finset.sum_congr rfl (fun i hi => hResidual i hi))

#print axioms finiteStateResidual_le_sum
end FiniteDensityOverlap

section ChannelMeetPreservation
variable {S T I : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable (P : I→Measure S) (Q : I→Measure T) [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (Q i)]
variable (D : PositiveBandArrow Q P)

theorem PositiveBandArrow.map_mono_finite {a b : Measure T} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (h : a≤b) : D.map a≤D.map b := by
  have he := (D.map_congr_finite (Measure.sub_add_cancel_of_le h)).symm.trans (D.add (b-a) a)
  exact (show D.map a≤D.map (b-a)+D.map a from Measure.le_add_left le_rfl).trans_eq he.symm

theorem PositiveBandArrow.map_sub_finite {a b : Measure T} [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC Q a) (h : a≤b) : D.map (b-a)=D.map b-D.map a := by
  letI := D.finite a ha
  have he := (D.map_congr_finite (Measure.sub_add_cancel_of_le h)).symm.trans (D.add (b-a) a)
  rw [he,Measure.add_sub_cancel]

theorem PositiveBandArrow.map_finset_sum_finite {J : Type*} (F : Finset J) (m : J→Measure T)
    [∀ j,IsFiniteMeasure (m j)] :
    D.map (∑ j∈F,m j)=∑ j∈F,D.map (m j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [D.zero]
  | @insert j F hj ih =>
    refine (D.map_congr_finite (Finset.sum_insert hj)).trans ?_
    rw [D.add,ih,Finset.sum_insert hj]

theorem positiveArrow_pair_meet
    (hRow : ∀ i,D.map (Q i)=P i)
    (hMass : ∀ (m : Measure T) [IsFiniteMeasure m], CountablyGeneratedAC Q m → D.map m univ=m univ)
    (hPair : ∀ i j,(Q i⊓Q j) univ=(P i⊓P j) univ) (i j : I) :
    D.map (Q i⊓Q j)=P i⊓P j := by
  let m := Q i⊓Q j
  letI : IsFiniteMeasure m := isFiniteMeasure_of_le _ (show m≤Q i from inf_le_left)
  have hm : CountablyGeneratedAC Q m := (CountablyGeneratedAC.generator Q i).mono inf_le_left
  letI := D.finite m hm
  apply Measure.eq_of_le_of_measure_univ_eq
  · exact le_inf ((D.map_mono_finite P Q inf_le_left).trans_eq (hRow i))
      ((D.map_mono_finite P Q inf_le_right).trans_eq (hRow j))
  · exact (hMass m hm).trans (hPair i j)

theorem finite_meet_unique_from_residual (F : Finset I) (hF : F.Nonempty)
    (a : Measure S) (hLe : a≤stateMeet P F hF)
    (hR : ∀ j∈F,P j-a≤∑ i∈F,(P j-(P j⊓P i))) :
    a=stateMeet P F hF := by
  letI : IsFiniteMeasure a := isFiniteMeasure_of_le _ hLe
  let m := finiteProfileReference P F
  let f (i : I) := (P i).rnDeriv m
  let E (j : F) : Set S := {x | ∀ i∈F,f j.val x≤f i x}
  have hf (i : I) : Measurable (f i) := Measure.measurable_rnDeriv _ _
  have hE (j : F) : MeasurableSet (E j) := by
    have e : E j = ⋂ i : F, {x | f j.val x≤f i.val x} := by
      ext x
      simp only [E,mem_ofPred_eq,mem_iInter,Subtype.forall]
    rw [e]
    exact MeasurableSet.iInter (fun i => measurableSet_le (hf j.1) (hf i.1))
  have hAC (i) (hi : i∈F) : P i≪m := (finiteProfileReference_dominates P F hi).absolutelyContinuous
  have hVan (j : F) (i : I) (hi : i∈F) : (P j.val-(P j.val⊓P i)) (E j)=0 := by
    have hPair : P j.val⊓P i=m.withDensity (fun x => min (f j.val x) (f i x)) :=
      finite_density_meet (hAC j.val j.property) (hAC i hi)
    letI : IsFiniteMeasure (P j.val⊓P i) := isFiniteMeasure_of_le _ (show P j.val⊓P i≤P j.val from inf_le_left)
    letI : IsFiniteMeasure (m.withDensity (fun x => min (f j.val x) (f i x))) := hPair ▸ inferInstance
    have hrep : P j.val=m.withDensity (f j.val) := (Measure.withDensity_rnDeriv_eq _ _ (hAC j.val j.property)).symm
    rw [hPair,hrep,← Measure.withDensity_sub (hf j.val) ((hf j.val).min (hf i)),withDensity_apply _ (hE j)]
    have hep : ∀ᵐ x ∂m.restrict (E j), (f j.val-(fun x => min (f j.val x) (f i x))) x=0 :=
      ae_restrict_of_forall_mem (hE j) (fun x hx => by
        change f j.val x-min (f j.val x) (f i x)=0
        rw [min_eq_left (hx i hi),tsub_self])
    rw [lintegral_congr_ae hep,lintegral_zero]
  have hLocal (j : F) : (stateMeet P F hF-a) (E j)=0 := by
    have hsum : (∑ i∈F,(P j.val-(P j.val⊓P i))) (E j)=0 := by
      rw [Measure.finsetSum_apply _ _ _]
      exact Finset.sum_eq_zero (fun i hi => hVan j i hi)
    apply nonpos_iff_eq_zero.mp
    have hMeet := stateMeet_le P F hF j.property
    have hal : a≤P j.val := hLe.trans hMeet
    rw [Measure.sub_apply (hE j) hLe]
    refine (tsub_le_tsub_right (hMeet (E j)) _).trans ?_
    rw [← Measure.sub_apply (hE j) hal]
    exact (hR j.val j.property (E j)).trans_eq hsum
  have hAll : (⋃ j : F,E j)=univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' hF (fun i => f i x)
    refine mem_iUnion.mpr ⟨⟨j,hj⟩,?_⟩
    show ∀ i∈F,f j x≤f i x
    intro i hi
    rw [← he]
    exact Finset.inf'_le _ hi
  have he : stateMeet P F hF-a=0 := Measure.measure_univ_eq_zero.mp (by
    rw [← hAll]
    exact measure_iUnion_null hLocal)
  simpa [he] using (Measure.sub_add_cancel_of_le hLe)

theorem positiveArrow_finite_meet
    (hRow : ∀ i,D.map (Q i)=P i)
    (hMass : ∀ (m : Measure T) [IsFiniteMeasure m], CountablyGeneratedAC Q m → D.map m univ=m univ)
    (hPair : ∀ i j,(Q i⊓Q j) univ=(P i⊓P j) univ)
    (F : Finset I) (hF : F.Nonempty) :
    D.map (stateMeet Q F hF)=stateMeet P F hF := by
  have hpair := positiveArrow_pair_meet P Q D hRow hMass hPair
  have hres (j : I) : ∀ i,IsFiniteMeasure (Q j⊓Q i) :=
    fun i => isFiniteMeasure_of_le _ (show Q j⊓Q i≤Q j from inf_le_left)
  apply finite_meet_unique_from_residual P F hF
  · exact stateMeet_greatest P F hF (fun i hi =>
      (D.map_mono_finite P Q (stateMeet_le Q F hF hi)).trans_eq (hRow i))
  · intro j hj
    letI : ∀ i,IsFiniteMeasure (Q j⊓Q i) := hres j
    rw [← hRow j,← D.map_sub_finite P Q
      ((CountablyGeneratedAC.generator Q j).mono (stateMeet_le Q F hF hj)) (stateMeet_le Q F hF hj)]
    apply (D.map_mono_finite P Q (finiteStateResidual_le_sum Q F hF hj)).trans_eq
    rw [D.map_finset_sum_finite P Q]
    apply Finset.sum_congr rfl
    intro i hi
    rw [D.map_sub_finite P Q ((CountablyGeneratedAC.generator Q j).mono (show Q j⊓Q i≤Q j from inf_le_left))
      (show Q j⊓Q i≤Q j from inf_le_left),hRow j,hpair j i]

#print axioms positiveArrow_finite_meet
end ChannelMeetPreservation

section CubeRieszReading
open Topology TopologicalSpace
open scoped Topology CompactlySupported
variable {X I : Type*} [MeasurableSpace X]

abbrev ThresholdCube (I : Type*) := I → Bool

local instance thresholdCubeBorel : MeasurableSpace (ThresholdCube I) := borel _
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

def coordUp (i : I) : Set (ThresholdCube I) := {z | z i = true}

theorem coordUp_clopen (i : I) : IsClopen (coordUp i) := by
  change IsClopen ((fun z : ThresholdCube I => z i) ⁻¹' ({true} : Set Bool))
  exact (isClopen_discrete _).preimage (continuous_apply i)

def cubeReadAlgebra (r : X → ThresholdCube I) : Subalgebra ℝ C(ThresholdCube I,ℝ) where
  carrier := {f | Measurable (f ∘ r)}
  mul_mem' := fun hf hg => Measurable.mul hf hg
  add_mem' := fun hf hg => Measurable.add hf hg
  zero_mem' := measurable_const
  one_mem' := measurable_const
  algebraMap_mem' := fun _ => measurable_const

noncomputable def clopenRealIndicator {K : Type*} [TopologicalSpace K] (U : Set K) (hU : IsClopen U) :
    C(K,ℝ) :=
  ⟨U.indicator (fun _ => 1),hU.continuous_indicator continuous_const⟩

theorem cubeReading_continuousMeasurable (r : X → ThresholdCube I)
    (hr : ∀ i,MeasurableSet (r ⁻¹' coordUp i))
    (f : C(ThresholdCube I,ℝ)) : Measurable (f ∘ r) := by
  classical
  let A := cubeReadAlgebra r
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ : ∃ i,x i≠y i := by
      by_contra! h
      exact hxy (funext h)
    refine ⟨clopenRealIndicator (coordUp i) (coordUp_clopen i),?_,?_⟩
    · refine ⟨clopenRealIndicator (coordUp i) (coordUp_clopen i),?_,rfl⟩
      change Measurable ((clopenRealIndicator (coordUp i) (coordUp_clopen i)) ∘ r)
      have he : ((clopenRealIndicator (coordUp i) (coordUp_clopen i)) ∘ r) =
          (r ⁻¹' coordUp i).indicator (fun _ => (1:ℝ)) := by
        funext z
        by_cases hz : r z∈coordUp i <;> simp [clopenRealIndicator,hz]
      rw [he]
      exact measurable_const.indicator (hr i)
    · have he : x i=true ∧ y i=false ∨ x i=false ∧ y i=true := by cases hx:x i <;> cases hy:y i <;> simp_all
      rcases he with h|h <;> simp [clopenRealIndicator,coordUp,h.1,h.2]
  have hf : f∈closure (A : Set C(ThresholdCube I,ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hA f
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hf
  apply measurable_of_tendsto_metrizable (fun n => hv n)
  exact tendsto_pi_nhds.mpr (fun x => ((continuous_eval_const (r x)).tendsto f).comp ht)

noncomputable def cubeReadingRieszFunctional (r : X→ThresholdCube I)
    (hr : ∀ i,MeasurableSet (r ⁻¹' coordUp i)) (μ : Measure X) [IsFiniteMeasure μ] :
    C_c(ThresholdCube I,ℝ) →ₚ[ℝ] ℝ := by
  have hInt (f : C_c(ThresholdCube I,ℝ)) : Integrable (f ∘ r) μ := by
    apply Integrable.of_bound (cubeReading_continuousMeasurable r hr f.toContinuousMap).aestronglyMeasurable
      ‖f.toContinuousMap‖
    exact Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f.toContinuousMap _
  exact ⟨{
    toFun := fun f => ∫ x, f (r x) ∂μ
    map_add' := fun f g => integral_add (hInt f) (hInt g)
    map_smul' := fun a f => integral_smul a (f ∘ r)
  }, by
    intro f g hfg
    exact integral_mono (hInt f) (hInt g) (fun x => hfg (r x))⟩

/-- Only coordinate Borelness is needed. No full-Borel map into the arbitrary cube is asserted. -/
noncomputable def cubeReadingLaw (r : X→ThresholdCube I)
    (hr : ∀ i,MeasurableSet (r ⁻¹' coordUp i)) (μ : Measure X) [IsFiniteMeasure μ] :
    Measure (ThresholdCube I) := RealRMK.rieszMeasure (cubeReadingRieszFunctional r hr μ)

instance cubeReadingLaw_finite (r : X→ThresholdCube I) (hr : ∀ i,MeasurableSet (r ⁻¹' coordUp i))
    (μ : Measure X) [IsFiniteMeasure μ] : IsFiniteMeasure (cubeReadingLaw r hr μ) :=
  inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure (cubeReadingRieszFunctional r hr μ)))

instance cubeReadingLaw_regular (r : X→ThresholdCube I) (hr : ∀ i,MeasurableSet (r ⁻¹' coordUp i))
    (μ : Measure X) [IsFiniteMeasure μ] : (cubeReadingLaw r hr μ).Regular :=
  RealRMK.regular_rieszMeasure _

theorem cubeReadingLaw_clopen (r : X→ThresholdCube I)
    (hr : ∀ i,MeasurableSet (r ⁻¹' coordUp i))
    (μ : Measure X) [IsFiniteMeasure μ] (U : Set (ThresholdCube I)) (hU : IsClopen U) :
    cubeReadingLaw r hr μ U=μ (r ⁻¹' U) := by
  have hpre : MeasurableSet (r ⁻¹' U) := by
    have he : r ⁻¹' U = ((clopenRealIndicator U hU) ∘ r) ⁻¹' ({1}:Set ℝ) := by
      ext x
      by_cases hx:r x∈U <;> simp [clopenRealIndicator,hx]
    rw [he]
    exact (cubeReading_continuousMeasurable r hr _) (measurableSet_singleton _)
  have hi := RealRMK.integral_rieszMeasure (cubeReadingRieszFunctional r hr μ)
    (CompactlySupportedContinuousMap.continuousMapEquiv (clopenRealIndicator U hU))
  change (∫ x, U.indicator (fun _ => (1:ℝ)) x ∂cubeReadingLaw r hr μ) =
    ∫ x, U.indicator (fun _ => (1:ℝ)) (r x) ∂μ at hi
  have he : (fun x => U.indicator (fun _ => (1:ℝ)) (r x)) =
      (r ⁻¹' U).indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx:r x∈U <;> simp [hx]
  rw [he] at hi
  change (∫ x, U.indicator 1 x ∂cubeReadingLaw r hr μ) =
    ∫ x, (r ⁻¹' U).indicator 1 x ∂μ at hi
  rw [integral_indicator_one hU.1.measurableSet,integral_indicator_one hpre] at hi
  exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp hi

#print axioms cubeReadingLaw_clopen
end CubeRieszReading

section ThresholdLayerCake
open Topology TopologicalSpace
open scoped Topology CompactlySupported
variable {I S : Type*} [MeasurableSpace S]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

def cubeUpAll (A : Finset I) : Set (ThresholdCube I) := ⋂ i∈ A, coordUp i
theorem cubeUpAll_clopen (A : Finset I) : IsClopen (cubeUpAll A) :=
  isClopen_biInter_finset (fun i _ => coordUp_clopen i)

noncomputable def stateThresholdDensity (P : I→Measure S) (i j : I) (x : S) : ℝ≥0∞ :=
  min ((P i⊓P j).rnDeriv (P i) x) 1

theorem stateThresholdDensity_measurable (P : I→Measure S) (i j : I) :
    Measurable (stateThresholdDensity P i j) :=
  (Measure.measurable_rnDeriv _ _).min measurable_const

theorem stateThresholdDensity_le_one (P : I→Measure S) (i j : I) (x : S) :
    stateThresholdDensity P i j x≤1 := min_le_right _ _

theorem stateThresholdDensity_ae (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (i j : I) :
    stateThresholdDensity P i j=ᵐ[P i] (P i⊓P j).rnDeriv (P i) := by
  letI : IsFiniteMeasure (P i⊓P j) := isFiniteMeasure_of_le _ (show P i⊓P j≤P i from inf_le_left)
  have h := finite_rnDeriv_mono_of_ac
    (Measure.absolutelyContinuous_of_le (show P i⊓P j≤P i from inf_le_left))
    (Measure.AbsolutelyContinuous.rfl (μ := P i)) (show P i⊓P j≤P i from inf_le_left)
  filter_upwards [h,Measure.rnDeriv_self (P i)] with x hx hy
  exact min_eq_left (hx.trans_eq hy)

noncomputable def thresholdUniform : Measure ℝ := volume.restrict (Ico (0:ℝ) 1)

instance thresholdUniform_probability : IsProbabilityMeasure thresholdUniform := by
  refine ⟨?_⟩
  rw [thresholdUniform,Measure.restrict_apply_univ,Real.volume_Ico]
  norm_num

noncomputable def stateThresholdMark (P : I→Measure S) (i : I) (x : S×ℝ) : ThresholdCube I :=
  fun j => decide (x.2 < (stateThresholdDensity P i j x.1).toReal)

theorem stateThresholdMark_measurable (P : I→Measure S) (i j : I) :
    MeasurableSet (stateThresholdMark P i ⁻¹' coordUp j) := by
  have he : stateThresholdMark P i ⁻¹' coordUp j =
      {x : S×ℝ | x.2<(stateThresholdDensity P i j x.1).toReal} := by
    ext x
    simp [stateThresholdMark,coordUp]
  rw [he]
  exact measurableSet_lt measurable_snd ((stateThresholdDensity_measurable P i j).ennreal_toReal.comp measurable_fst)

noncomputable def thresholdSublaw (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (i : I) (E : Set S) :
    Measure (ThresholdCube I) :=
  cubeReadingLaw (stateThresholdMark P i) (stateThresholdMark_measurable P i)
    ((P i).restrict E |>.prod thresholdUniform)

instance thresholdSublaw_finite (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (i : I) (E : Set S) :
    IsFiniteMeasure (thresholdSublaw P i E) :=
  cubeReadingLaw_finite _ _ _

instance thresholdSublaw_regular (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)] (i : I) (E : Set S) :
    (thresholdSublaw P i E).Regular :=
  cubeReadingLaw_regular _ _ _

theorem stateMeet_pairInf_left (P : I→Measure S) (A : Finset I) (hA : A.Nonempty)
    {i : I} (hi : i∈A) : stateMeet (fun j => P i⊓P j) A hA = stateMeet P A hA := by
  apply le_antisymm
  · refine stateMeet_greatest P A hA (fun j hj => ?_)
    exact (stateMeet_le _ A hA hj).trans inf_le_right
  · refine stateMeet_greatest (fun j => P i⊓P j) A hA (fun j hj => ?_)
    exact le_inf (stateMeet_le P A hA hi) (stateMeet_le P A hA hj)

theorem thresholdSublaw_upAll (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (A : Finset I) {i : I} (hi : i∈A) {E : Set S} (hE : MeasurableSet E) :
    thresholdSublaw P i E (cubeUpAll A) = stateMeet P A ⟨i,hi⟩ E := by
  have hA : A.Nonempty := ⟨i,hi⟩
  let d (x : S) : ℝ≥0∞ := A.inf' hA (fun j => stateThresholdDensity P i j x)
  have hd (x : S) : d x≤1 := (Finset.inf'_le _ hi).trans (stateThresholdDensity_le_one P i i x)
  have hD (x : S) : d x≠∞ := ne_of_lt ((hd x).trans_lt (by simp))
  have hmark : MeasurableSet (stateThresholdMark P i ⁻¹' cubeUpAll A) := by
    unfold cubeUpAll
    simp only [preimage_iInter]
    exact A.measurableSet_biInter (fun j _ => stateThresholdMark_measurable P i j)
  unfold thresholdSublaw
  rw [cubeReadingLaw_clopen _ _ _ _ (cubeUpAll_clopen A),Measure.prod_apply hmark]
  have hinner (x : S) : thresholdUniform
      (Prod.mk x ⁻¹' (stateThresholdMark P i ⁻¹' cubeUpAll A))=d x := by
    have he : Prod.mk x ⁻¹' (stateThresholdMark P i ⁻¹' cubeUpAll A)=Iio (d x).toReal := by
      ext t
      simp only [mem_preimage,cubeUpAll,mem_iInter,coordUp,mem_ofPred_eq,stateThresholdMark,
        decide_eq_true_eq,mem_Iio]
      constructor
      · intro ht
        obtain ⟨j,hj,heq⟩ := Finset.exists_mem_eq_inf' (show A.Nonempty from ⟨i,hi⟩)
          (fun j => stateThresholdDensity P i j x)
        exact (ht j hj).trans_eq (congrArg ENNReal.toReal heq.symm)
      · intro ht j hj
        exact ht.trans_le (ENNReal.toReal_mono
          (ne_of_lt ((stateThresholdDensity_le_one P i j x).trans_lt (by simp)))
          (Finset.inf'_le _ hj))
    rw [thresholdUniform,he,Measure.restrict_apply (show MeasurableSet (Iio (d x).toReal) from measurableSet_Iio)]
    have hb : (d x).toReal≤1 := by
      simpa using ENNReal.toReal_mono (show (1:ℝ≥0∞)≠∞ by simp) (hd x)
    have he' : Iio (d x).toReal ∩ Ico (0:ℝ) 1 = Ico 0 (d x).toReal := by
      ext t
      simp only [mem_inter_iff,mem_Iio,mem_Ico]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le hb⟩⟩
    rw [he',Real.volume_Ico,sub_zero,ENNReal.ofReal_toReal (hD x)]
  simp_rw [hinner]
  let R (j : I) := P i⊓P j
  letI (j : I) : IsFiniteMeasure (R j) := isFiniteMeasure_of_le _ (show R j≤P i from inf_le_left)
  have hAC (j : I) (_ : j∈A) : R j≪P i := Measure.absolutelyContinuous_of_le inf_le_left
  have hAE : ∀ᵐ x ∂P i, ∀ j : A,stateThresholdDensity P i j.val x=(R j.val).rnDeriv (P i) x :=
    ae_all_iff.mpr (fun j => stateThresholdDensity_ae P i j.val)
  have he : d =ᵐ[P i] finiteDensityMeet (P i) R A ⟨i,hi⟩ :=
    by
    filter_upwards [hAE] with x hx
    apply le_antisymm <;> apply (Finset.le_inf'_iff hA _).mpr <;> intro j hj
    · exact (Finset.inf'_le _ hj).trans_eq (hx ⟨j,hj⟩)
    · exact (Finset.inf'_le _ hj).trans_eq (hx ⟨j,hj⟩).symm
  rw [lintegral_congr_ae (ae_restrict_of_ae he),← withDensity_apply _ hE]
  exact congrArg (fun ν : Measure S => ν E)
    (((stateMeet_withDensity (P i) R A hA hAC).symm).trans (stateMeet_pairInf_left P A hA hi))

#print axioms thresholdSublaw_upAll
end ThresholdLayerCake

section CubePositiveMomentUniqueness
open Topology TopologicalSpace
open scoped Topology CompactlySupported
variable {I : Type*}
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩

theorem cubeUpAll_union [DecidableEq I] (A B : Finset I) :
    cubeUpAll (A∪B)=cubeUpAll A∩cubeUpAll B := by
  ext z
  simp only [cubeUpAll,mem_iInter,mem_inter_iff,Finset.mem_union]
  constructor
  · exact fun h => ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩
  · exact fun h i hi => hi.elim (h.1 i) (h.2 i)

noncomputable def cubeUpTest (A : Finset I) : C(ThresholdCube I,ℝ) :=
  clopenRealIndicator (cubeUpAll A) (cubeUpAll_clopen A)

theorem cubeUpTest_eval (A : Finset I) (z : ThresholdCube I) :
    cubeUpTest A z=(cubeUpAll A).indicator 1 z := by
  unfold cubeUpTest clopenRealIndicator
  rfl

theorem cubeUpTest_empty : cubeUpTest (∅ : Finset I)=1 := by
  ext z
  simp [cubeUpTest_eval,cubeUpAll]

theorem cubeUpTest_mul [DecidableEq I] (A B : Finset I) : cubeUpTest A*cubeUpTest B=cubeUpTest (A∪B) := by
  ext z
  simp only [ContinuousMap.mul_apply,cubeUpTest_eval,cubeUpAll_union]
  by_cases ha:z∈cubeUpAll A <;> by_cases hb:z∈cubeUpAll B <;> simp [ha,hb]

noncomputable def cubeUpTestMonoid (I : Type*) : Submonoid C(ThresholdCube I,ℝ) where
  carrier := range cubeUpTest
  one_mem' := ⟨∅,cubeUpTest_empty⟩
  mul_mem' := by
    classical
    rintro _ _ ⟨A,rfl⟩ ⟨B,rfl⟩
    exact ⟨A∪B,(cubeUpTest_mul A B).symm⟩

theorem cubeLaw_eq_of_positive_moments (a b : Measure (ThresholdCube I))
    [IsFiniteMeasure a] [IsFiniteMeasure b] [a.Regular] [b.Regular]
    (h : ∀ A : Finset I,a (cubeUpAll A)=b (cubeUpAll A)) : a=b := by
  classical
  let M := cubeUpTestMonoid I
  let A := Algebra.adjoin ℝ (M : Set C(ThresholdCube I,ℝ))
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ : ∃ i,x i≠y i := by
      by_contra! h
      exact hxy (funext h)
    refine ⟨cubeUpTest {i},⟨cubeUpTest {i},Algebra.subset_adjoin (show cubeUpTest {i}∈M from ⟨{i},rfl⟩),rfl⟩,?_⟩
    have he : x i=true ∧ y i=false ∨ x i=false ∧ y i=true := by cases hx:x i <;> cases hy:y i <;> simp_all
    rcases he with h|h <;> simp [cubeUpTest_eval,cubeUpAll,coordUp,h.1,h.2]
  let L := Phi26.radonIntegralDual a-Phi26.radonIntegralDual b
  have ht (F : Finset I) : L (cubeUpTest F)=0 := by
    change (∫ x, cubeUpTest F x ∂a)-(∫ x, cubeUpTest F x ∂b)=0
    simp_rw [cubeUpTest_eval]
    rw [integral_indicator_one (cubeUpAll_clopen F).1.measurableSet,
      integral_indicator_one (cubeUpAll_clopen F).1.measurableSet]
    exact sub_eq_zero.mpr (congrArg ENNReal.toReal (h F))
  have hAnn : ∀ f : C(ThresholdCube I,ℝ), f∈A → L f=0 := by
    intro f hf
    have he : f∈Submodule.span ℝ (M : Set C(ThresholdCube I,ℝ)) := by
      change f ∈ A.toSubmodule at hf
      simpa [A, Algebra.adjoin_eq_span, M.closure_eq] using hf
    exact Submodule.span_induction
      (fun u hu => by obtain ⟨F,rfl⟩ := hu; exact ht F)
      (map_zero L)
      (fun u v _ _ hu hv => by rw [map_add,hu,hv,add_zero])
      (fun c u _ hu => by rw [map_smul,hu,smul_zero]) he
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  have hc : closure (A : Set C(ThresholdCube I,ℝ)) ⊆ {f | L f=0} :=
    closure_minimal hAnn (isClosed_eq L.continuous continuous_const)
  have hg : L g.toContinuousMap=0 :=
    hc (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hA _)
  exact sub_eq_zero.mp hg

#print axioms cubeLaw_eq_of_positive_moments
end CubePositiveMomentUniqueness

section ThresholdSublawCompatibility
open Topology TopologicalSpace
open scoped Topology CompactlySupported
variable {I S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]

theorem cubeUpAll_insert [DecidableEq I] (i : I) (F : Finset I) :
    cubeUpAll (insert i F)=cubeUpAll F ∩ coordUp i := by
  ext z
  simp only [cubeUpAll,mem_iInter,mem_inter_iff,Finset.mem_insert]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inr hj),h i (Or.inl rfl)⟩,
    fun h j hj => hj.elim (fun he => he.symm ▸ h.2) (h.1 j)⟩

theorem thresholdSublaw_mass (i : I) {E : Set S} (_hE : MeasurableSet E) :
    thresholdSublaw P i E univ=P i E := by
  unfold thresholdSublaw
  rw [cubeReadingLaw_clopen _ _ _ _ isClopen_univ,preimage_univ,← Set.univ_prod_univ (α := S) (β := ℝ),Measure.prod_prod,
    show thresholdUniform univ=1 from measure_univ, mul_one, Measure.restrict_apply_univ]

theorem thresholdSublaw_on_coord (i : I) {E : Set S} (hE : MeasurableSet E) :
    (thresholdSublaw P i E).restrict (coordUp i)=thresholdSublaw P i E := by
  classical
  apply Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self
  rw [Measure.restrict_apply_univ,thresholdSublaw_mass P i hE]
  have he : cubeUpAll ({i} : Finset I)=coordUp i := by simp [cubeUpAll]
  rw [← he,thresholdSublaw_upAll P {i} (Finset.mem_singleton_self i) hE]
  simp [stateMeet]

theorem thresholdSublaw_upAny [DecidableEq I] (i : I) (F : Finset I) {E : Set S} (hE : MeasurableSet E) :
    thresholdSublaw P i E (cubeUpAll F) =
      stateMeet P (insert i F) ⟨i,Finset.mem_insert_self i F⟩ E := by
  rw [← thresholdSublaw_upAll P (insert i F) (Finset.mem_insert_self i F) hE,cubeUpAll_insert]
  rw [← Measure.restrict_apply (cubeUpAll_clopen F).1.measurableSet,thresholdSublaw_on_coord P i hE]

theorem thresholdSublaw_overlap (i j : I) {E : Set S} (hE : MeasurableSet E) :
    (thresholdSublaw P i E).restrict (coordUp j)=(thresholdSublaw P j E).restrict (coordUp i) := by
  classical
  letI : ((thresholdSublaw P i E).restrict (coordUp j)).Regular :=
    ordinary_finite_regular_of_ac Measure.restrict_le_self.absolutelyContinuous
  letI : ((thresholdSublaw P j E).restrict (coordUp i)).Regular :=
    ordinary_finite_regular_of_ac Measure.restrict_le_self.absolutelyContinuous
  apply cubeLaw_eq_of_positive_moments
  intro A
  rw [Measure.restrict_apply (cubeUpAll_clopen A).1.measurableSet,
    Measure.restrict_apply (cubeUpAll_clopen A).1.measurableSet,← cubeUpAll_insert,← cubeUpAll_insert,
    thresholdSublaw_upAny P i _ hE,thresholdSublaw_upAny P j _ hE]
  have he : insert i (insert j A)=insert j (insert i A) := Finset.insert_comm _ _ _
  have he' (A : Finset I) (hA : A.Nonempty) (B : Finset I) (hB : B.Nonempty)
      (h : A=B) : stateMeet P A hA=stateMeet P B hB := by subst B; rfl
  exact congrArg (fun ν : Measure S => ν E) (he' _ _ _ _ he)

theorem thresholdSublaw_add (i : I) {E F : Set S} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEF : Disjoint E F) : thresholdSublaw P i (E∪F)=thresholdSublaw P i E+thresholdSublaw P i F := by
  classical
  apply cubeLaw_eq_of_positive_moments
  intro A
  rw [Measure.add_apply,thresholdSublaw_upAny P i _ (hE.union hF),thresholdSublaw_upAny P i _ hE,
    thresholdSublaw_upAny P i _ hF,measure_union hEF hF]

theorem thresholdSublaw_mono (i : I) {E F : Set S} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEF : E⊆F) : thresholdSublaw P i E≤thresholdSublaw P i F := by
  rw [← Set.union_sdiff_cancel hEF,thresholdSublaw_add P i hE (hF.diff hE) disjoint_sdiff_right]
  exact Measure.le_add_right le_rfl

theorem thresholdSublaw_empty (i : I) : thresholdSublaw P i ∅=0 :=
  Measure.measure_univ_eq_zero.mp (by rw [thresholdSublaw_mass P i MeasurableSet.empty,measure_empty])

theorem thresholdSublaw_iUnion (i : I) (E : ℕ→Set S) (hE : ∀ n,MeasurableSet (E n))
    (hd : Pairwise (Disjoint on E)) :
    thresholdSublaw P i (⋃ n,E n)=Measure.sum (fun n => thresholdSublaw P i (E n)) := by
  classical
  let t := thresholdSublaw P i (⋃ n,E n)
  let s := Measure.sum (fun n => thresholdSublaw P i (E n))
  have hFin (A : Finset ℕ) :
      ∑ n∈A,thresholdSublaw P i (E n) = thresholdSublaw P i (⋃ n∈A,E n) := by
    induction A using Finset.induction_on with
    | empty => simp [thresholdSublaw_empty P i]
    | @insert n A hn ih =>
      rw [Finset.sum_insert hn,ih,Finset.set_biUnion_insert,thresholdSublaw_add P i (hE n)]
      · exact A.measurableSet_biUnion (fun n _ => hE n)
      · exact disjoint_iUnion_right.mpr (fun m => disjoint_iUnion_right.mpr (fun hm =>
          hd (fun he => hn (he ▸ hm))))
  have hLe : s≤t := by
    refine Measure.le_iff.mpr (fun C hC => ?_)
    rw [Measure.sum_apply _ hC,ENNReal.tsum_eq_iSup_sum]
    refine iSup_le (fun A => ?_)
    rw [← Measure.finsetSum_apply, hFin A]
    exact thresholdSublaw_mono P i (A.measurableSet_biUnion (fun n _ => hE n))
      (MeasurableSet.iUnion hE) (iUnion₂_subset (fun n _ => subset_iUnion E n)) C
  letI : IsFiniteMeasure s := isFiniteMeasure_of_le _ hLe
  letI : s.Regular := ordinary_finite_regular_of_ac hLe.absolutelyContinuous
  change t=s
  apply cubeLaw_eq_of_positive_moments
  intro A
  rw [thresholdSublaw_upAny P i A (MeasurableSet.iUnion hE),
    Measure.sum_apply _ (cubeUpAll_clopen A).1.measurableSet,measure_iUnion hd hE]
  exact tsum_congr (fun n => (thresholdSublaw_upAny P i A (hE n)).symm)

#print axioms thresholdSublaw_overlap
#print axioms thresholdSublaw_iUnion
end ThresholdSublawCompatibility

section PrincipalThresholdReadout
open Topology TopologicalSpace
open scoped Topology CompactlySupported
variable {I S : Type*} [MeasurableSpace S]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]

noncomputable def thresholdExperiment (i : I) : Measure (ThresholdCube I) :=
  thresholdSublaw P i univ

instance thresholdExperiment_finite (i : I) : IsFiniteMeasure (thresholdExperiment P i) :=
  thresholdSublaw_finite _ _ _

instance thresholdExperiment_regular (i : I) : (thresholdExperiment P i).Regular :=
  thresholdSublaw_regular _ _ _

theorem thresholdExperiment_same_of_profile {T : Type*} [MeasurableSpace T]
    (Q : I→Measure T) [∀ i,IsFiniteMeasure (Q i)]
    (h : ∀ (F : Finset I) (hF : F.Nonempty), stateMeet P F hF univ=stateMeet Q F hF univ) :
    thresholdExperiment P=thresholdExperiment Q := by
  classical
  funext i
  apply cubeLaw_eq_of_positive_moments
  intro F
  unfold thresholdExperiment
  rw [thresholdSublaw_upAny P i F MeasurableSet.univ,thresholdSublaw_upAny Q i F MeasurableSet.univ]
  exact h _ _

theorem stateMeet_threshold (F : Finset I) {i : I} (hi : i∈F) :
    stateMeet (thresholdExperiment P) F ⟨i,hi⟩=(thresholdExperiment P i).restrict (cubeUpAll F) := by
  classical
  have hF : MeasurableSet (cubeUpAll F) := (cubeUpAll_clopen F).1.measurableSet
  have hC (j : I) : MeasurableSet (coordUp j) := (coordUp_clopen j).1.measurableSet
  have hSubset (j : I) (hj : j∈F) : cubeUpAll F⊆coordUp j := by
    intro z hz
    exact mem_iInter.mp (mem_iInter.mp hz j) hj
  apply le_antisymm
  · intro C
    let m := stateMeet (thresholdExperiment P) F ⟨i,hi⟩
    have hle (j : I) (hj : j∈F) : m≤thresholdExperiment P j :=
      stateMeet_le _ _ ⟨i,hi⟩ hj
    letI : IsFiniteMeasure m := isFiniteMeasure_of_le _ (hle i hi)
    have hn : m (cubeUpAll F)ᶜ=0 := by
      have he : (cubeUpAll F)ᶜ=⋃ j : F,(coordUp j.val)ᶜ := by
        ext z
        simp [cubeUpAll]
      rw [he]
      apply measure_iUnion_null
      intro j
      have hh := thresholdSublaw_on_coord P j.val (E := univ) MeasurableSet.univ
      have hz := congrArg (fun ν : Measure (ThresholdCube I) => ν (coordUp j.val)ᶜ) hh
      change ((thresholdExperiment P j.val).restrict (coordUp j.val)) (coordUp j.val)ᶜ =
        thresholdExperiment P j.val (coordUp j.val)ᶜ at hz
      rw [Measure.restrict_apply (hC j.val).compl,compl_inter_self,measure_empty] at hz
      exact le_antisymm (((hle j.val j.property) _).trans hz.symm.le) (by positivity)
    have e : m.restrict (cubeUpAll F)=m := by
      apply Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self
      rw [Measure.restrict_apply_univ,← measure_add_measure_compl hF,hn,add_zero]
    exact (congrArg (fun z : Measure (ThresholdCube I) => z C) e).symm.le.trans
      ((Measure.restrict_mono Subset.rfl (hle i hi)) C)
  · apply stateMeet_greatest _ _ ⟨i,hi⟩
    intro j hj
    have h₁ : (thresholdExperiment P i).restrict (coordUp j)=
        (thresholdExperiment P j).restrict (coordUp i) :=
      thresholdSublaw_overlap P i j MeasurableSet.univ
    have hx : ((thresholdExperiment P i).restrict (coordUp j)).restrict (cubeUpAll F)=
        (thresholdExperiment P i).restrict (cubeUpAll F) := by
      rw [Measure.restrict_restrict hF,inter_eq_left.mpr (hSubset j hj)]
    rw [← hx,h₁]
    exact Measure.restrict_le_self.trans Measure.restrict_le_self

theorem thresholdSublaw_le_row (i : I) {E : Set S} (hE : MeasurableSet E) :
    thresholdSublaw P i E≤thresholdExperiment P i :=
  thresholdSublaw_mono P i hE MeasurableSet.univ (subset_univ E)

def principalThresholdReadout (i : I) (ν : Measure (ThresholdCube I)) : Measure S :=
  Measure.ofMeasurable (fun E _ => ∫⁻ z, ν.rnDeriv (thresholdExperiment P i) z ∂thresholdSublaw P i E)
    (by rw [thresholdSublaw_empty P i,lintegral_zero_measure])
    (fun {E} hE hd => by rw [thresholdSublaw_iUnion P i E hE hd,lintegral_sum_measure])

theorem principalThresholdReadout_eval (i : I) (ν : Measure (ThresholdCube I))
    {E : Set S} (hE : MeasurableSet E) :
    principalThresholdReadout P i ν E =
      ∫⁻ z, ν.rnDeriv (thresholdExperiment P i) z ∂thresholdSublaw P i E :=
  Measure.ofMeasurable_apply E hE

theorem principalThresholdReadout_dual (i : I) (ν : Measure (ThresholdCube I))
    [IsFiniteMeasure ν] (hν : ν≪thresholdExperiment P i) {E : Set S} (hE : MeasurableSet E) :
    principalThresholdReadout P i ν E =
      ∫⁻ z, (thresholdSublaw P i E).rnDeriv (thresholdExperiment P i) z ∂ν := by
  rw [principalThresholdReadout_eval P i ν hE]
  calc
    _ = ∫⁻ z, (thresholdSublaw P i E).rnDeriv (thresholdExperiment P i) z *
          ν.rnDeriv (thresholdExperiment P i) z ∂thresholdExperiment P i := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (thresholdSublaw_le_row P i hE).absolutelyContinuous]
      rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)]
      rfl
    _ = _ := by
      conv_rhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hν]
      rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)]
      simp only [Pi.mul_apply,mul_comm]

theorem principalThresholdReadout_le_row_null (i : I) (ν : Measure (ThresholdCube I)) :
    principalThresholdReadout P i ν≪P i := by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  rw [principalThresholdReadout_eval P i ν hE]
  have hzero : thresholdSublaw P i E=0 := Measure.measure_univ_eq_zero.mp
    ((thresholdSublaw_mass P i hE).trans hz)
  rw [hzero,lintegral_zero_measure]

theorem principalThresholdReadout_mass (i : I) {ν : Measure (ThresholdCube I)}
    [IsFiniteMeasure ν] (hν : ν≪thresholdExperiment P i) :
    principalThresholdReadout P i ν univ=ν univ := by
  rw [principalThresholdReadout_dual P i ν hν MeasurableSet.univ]
  have he : (thresholdExperiment P i).rnDeriv (thresholdExperiment P i)=ᵐ[ν] fun _ => 1 :=
    hν (Measure.rnDeriv_self (thresholdExperiment P i))
  change (∫⁻ z, (thresholdExperiment P i).rnDeriv (thresholdExperiment P i) z ∂ν)=ν univ
  rw [lintegral_congr_ae he,lintegral_const,one_mul]

theorem principalThresholdReadout_row (i : I) :
    principalThresholdReadout P i (thresholdExperiment P i)=P i := by
  ext1 E hE
  rw [principalThresholdReadout_eval P i (thresholdExperiment P i) hE]
  have he : (thresholdExperiment P i).rnDeriv (thresholdExperiment P i)=ᵐ[thresholdSublaw P i E] fun _ => 1 :=
    (thresholdSublaw_le_row P i hE).absolutelyContinuous (Measure.rnDeriv_self (thresholdExperiment P i))
  rw [lintegral_congr_ae he,lintegral_const,one_mul,thresholdSublaw_mass P i hE]

#print axioms stateMeet_threshold
#print axioms principalThresholdReadout_dual
end PrincipalThresholdReadout

section ReadoutPasting
open Topology TopologicalSpace
open scoped Topology CompactlySupported
variable {I S : Type*} [MeasurableSpace S]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]

theorem thresholdSublaw_agreeOn (i j : I) {C : Set (ThresholdCube I)}
    (hC : MeasurableSet C) (hi : C⊆coordUp i) (hj : C⊆coordUp j)
    {E : Set S} (hE : MeasurableSet E) :
    (thresholdSublaw P i E).restrict C=(thresholdSublaw P j E).restrict C := by
  have a : ((thresholdSublaw P i E).restrict (coordUp j)).restrict C=
      (thresholdSublaw P i E).restrict C := by rw [Measure.restrict_restrict hC,inter_eq_left.mpr hj]
  have b : ((thresholdSublaw P j E).restrict (coordUp i)).restrict C=
      (thresholdSublaw P j E).restrict C := by rw [Measure.restrict_restrict hC,inter_eq_left.mpr hi]
  rw [← a,← b,thresholdSublaw_overlap P i j hE]

theorem rnDeriv_restrict_both_ae {X : Type*} [MeasurableSpace X]
    {a b : Measure X} [IsFiniteMeasure a] [IsFiniteMeasure b] (hab : a≪b)
    {C : Set X} (hC : MeasurableSet C) :
    (a.restrict C).rnDeriv (b.restrict C)=ᵐ[b.restrict C] a.rnDeriv b := by
  have h := Measure.rnDeriv_withDensity (b.restrict C) (Measure.measurable_rnDeriv a b)
  have he : a.restrict C=(b.restrict C).withDensity (a.rnDeriv b) := by
    rw [← restrict_withDensity hC,Measure.withDensity_rnDeriv_eq a b hab]
  rw [← he] at h
  exact h

theorem principalThresholdReadout_localAgree (i j : I) {C : Set (ThresholdCube I)}
    (hC : MeasurableSet C) (hi : C⊆coordUp i) (hj : C⊆coordUp j)
    (ν : Measure (ThresholdCube I)) [IsFiniteMeasure ν]
    (hν : ν≪(thresholdExperiment P i).restrict C) :
    principalThresholdReadout P i ν=principalThresholdReadout P j ν := by
  have hBase : (thresholdExperiment P i).restrict C=(thresholdExperiment P j).restrict C :=
    thresholdSublaw_agreeOn P i j hC hi hj MeasurableSet.univ
  have hνj : ν≪(thresholdExperiment P j).restrict C := hBase ▸ hν
  ext1 E hE
  rw [principalThresholdReadout_dual P i ν (hν.trans Measure.restrict_le_self.absolutelyContinuous) hE,
    principalThresholdReadout_dual P j ν (hνj.trans Measure.restrict_le_self.absolutelyContinuous) hE]
  apply lintegral_congr_ae
  have hiE := rnDeriv_restrict_both_ae (thresholdSublaw_le_row P i hE).absolutelyContinuous hC
  have hjE := rnDeriv_restrict_both_ae (thresholdSublaw_le_row P j hE).absolutelyContinuous hC
  have hi' : _ =ᵐ[ν] _ := hν hiE
  have hj' : _ =ᵐ[ν] _ := hνj hjE
  refine hi'.symm.trans (EventuallyEq.trans ?_ hj')
  rw [hBase,thresholdSublaw_agreeOn P i j hC hi hj hE]

theorem threshold_restrict_ac_row (i : I) {ν : Measure (ThresholdCube I)}
    (hν : CountablyGeneratedAC (thresholdExperiment P) ν) :
    ν.restrict (coordUp i) ≪ thresholdExperiment P i := by
  obtain ⟨J, hJ, hν⟩ := hν
  letI : Countable J := hJ.to_subtype
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  rw [Measure.restrict_apply hE]
  apply hν
  rw [Measure.sum_apply _ (hE.inter (coordUp_clopen i).1.measurableSet)]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  rw [← Measure.restrict_apply hE,show (thresholdExperiment P j.val).restrict (coordUp i)=
      (thresholdExperiment P i).restrict (coordUp j.val) from
      thresholdSublaw_overlap P j.val i MeasurableSet.univ]
  exact le_antisymm (Measure.restrict_le_self E |>.trans hz.le) (by positivity)

theorem threshold_restrict_subset_ac_row (i : I) {ν : Measure (ThresholdCube I)}
    (hν : CountablyGeneratedAC (thresholdExperiment P) ν) {C : Set (ThresholdCube I)}
    (hC : MeasurableSet C) (hi : C⊆coordUp i) :
    ν.restrict C ≪ (thresholdExperiment P i).restrict C := by
  have h := (Measure.restrict_mono hi (le_refl ν)).absolutelyContinuous.trans (threshold_restrict_ac_row P i hν)
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hz
  rw [Measure.restrict_apply hE]
  have hzero : (thresholdExperiment P i) (E∩C)=0 := by rwa [Measure.restrict_apply hE] at hz
  have he : ν.restrict C (E∩C)=ν (E∩C) := by rw [Measure.restrict_apply (hE.inter hC),inter_assoc,inter_self]
  rw [← he]
  exact h hzero

def thresholdPastingCells (r : ℕ→I) (n : ℕ) : Set (ThresholdCube I) :=
  disjointed (fun n => coordUp (r n)) n

theorem thresholdPastingCells_measurable (r : ℕ→I) (n : ℕ) :
    MeasurableSet (thresholdPastingCells r n) :=
  MeasurableSet.disjointed (fun n => (coordUp_clopen (r n)).1.measurableSet) n

theorem thresholdPastingCells_subset (r : ℕ→I) (n : ℕ) :
    thresholdPastingCells r n⊆coordUp (r n) := disjointed_subset _ n

theorem thresholdPastingCells_disjoint (r : ℕ→I) :
    Pairwise (Disjoint on thresholdPastingCells r) := disjoint_disjointed _

theorem exists_thresholdPasting_cover [Nonempty I] {ν : Measure (ThresholdCube I)}
    (hν : CountablyGeneratedAC (thresholdExperiment P) ν) :
    ∃ r : ℕ→I,ν.restrict (⋃ n,thresholdPastingCells r n)=ν := by
  obtain ⟨J,hJ,hν⟩ := hν
  obtain ⟨r,hr⟩ := countable_iff_exists_subset_range.mp hJ
  let U := ⋃ n,thresholdPastingCells r n
  have hU : MeasurableSet U := MeasurableSet.iUnion (thresholdPastingCells_measurable r)
  have hSub (j : J) : coordUp j.val⊆U := by
    obtain ⟨n,hn⟩ := hr j.property
    rw [← hn]
    unfold U thresholdPastingCells
    rw [iUnion_disjointed]
    exact subset_iUnion (fun n => coordUp (r n)) n
  have hNull : ν Uᶜ=0 := hν (by
    rw [Measure.sum_apply _ hU.compl]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    have h := congrArg (fun a : Measure (ThresholdCube I) => a Uᶜ)
      (thresholdSublaw_on_coord P j.val MeasurableSet.univ)
    change ((thresholdExperiment P j.val).restrict (coordUp j.val)) Uᶜ=
      thresholdExperiment P j.val Uᶜ at h
    have he : Uᶜ ∩ coordUp j.val=∅ := disjoint_iff_inter_eq_empty.mp
      (disjoint_compl_left_iff_subset.mpr (hSub j))
    rw [Measure.restrict_apply hU.compl,he,measure_empty] at h
    exact h.symm)
  refine ⟨r,?_⟩
  ext1 E hE
  change ν.restrict U E=ν E
  rw [Measure.restrict_apply hE,← measure_inter_add_sdiff E hU,
    measure_mono_null (sdiff_subset_compl E U) hNull,add_zero]

#print axioms principalThresholdReadout_localAgree
#print axioms exists_thresholdPasting_cover
end ReadoutPasting

section GlobalThresholdChannel
open Topology TopologicalSpace
open scoped Topology CompactlySupported
variable {I S : Type*} [MeasurableSpace S]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]

def thresholdCovered (r : ℕ→I) (ν : Measure (ThresholdCube I)) : Prop :=
    ν.restrict (⋃ n,thresholdPastingCells r n)=ν

theorem thresholdCovered.mono {r : ℕ→I} {a b : Measure (ThresholdCube I)}
    (hb : thresholdCovered r b) (ha : a≪b) : thresholdCovered r a := by
  let U := ⋃ n,thresholdPastingCells r n
  have hU : MeasurableSet U := MeasurableSet.iUnion (thresholdPastingCells_measurable r)
  have hx := congrArg (fun c : Measure (ThresholdCube I) => c Uᶜ) hb
  change b.restrict U Uᶜ=b Uᶜ at hx
  rw [Measure.restrict_apply hU.compl,compl_inter_self,measure_empty] at hx
  have hnull := ha hx.symm
  ext1 E hE
  change a.restrict U E=a E
  rw [Measure.restrict_apply hE,← measure_inter_add_sdiff E hU,
    measure_mono_null (sdiff_subset_compl E U) hnull,add_zero]

def thresholdReadoutUsing (r : ℕ→I) (ν : Measure (ThresholdCube I)) : Measure S :=
  Measure.sum (fun n => principalThresholdReadout P (r n) (ν.restrict (thresholdPastingCells r n)))

theorem principalThresholdReadout_split (i : I) (ν : Measure (ThresholdCube I))
    [IsFiniteMeasure ν] (hν : ν≪thresholdExperiment P i)
    (C : ℕ→Set (ThresholdCube I)) (hC : ∀ n,MeasurableSet (C n))
    (hd : Pairwise (Disjoint on C)) (hcover : ν.restrict (⋃ n,C n)=ν) :
    principalThresholdReadout P i ν=
      Measure.sum (fun n => principalThresholdReadout P i (ν.restrict (C n))) := by
  ext1 E hE
  rw [Measure.sum_apply _ hE,principalThresholdReadout_dual P i ν hν hE]
  have he (n : ℕ) : principalThresholdReadout P i (ν.restrict (C n)) E=
      ∫⁻ z, (thresholdSublaw P i E).rnDeriv (thresholdExperiment P i) z ∂ν.restrict (C n) :=
    principalThresholdReadout_dual P i _ (Measure.restrict_le_self.absolutelyContinuous.trans hν) hE
  simp_rw [he,← lintegral_sum_measure]
  congr 1
  rw [← Measure.restrict_iUnion hd hC,hcover]

theorem thresholdReadoutUsing_congr (r s : ℕ→I) (ν : Measure (ThresholdCube I))
    [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (thresholdExperiment P) ν)
    (hr : thresholdCovered r ν) (hs : thresholdCovered s ν) :
    thresholdReadoutUsing P r ν=thresholdReadoutUsing P s ν := by
  let C := thresholdPastingCells r
  let D := thresholdPastingCells s
  have hC := thresholdPastingCells_measurable r
  have hD := thresholdPastingCells_measurable s
  have h₁ (n : ℕ) : principalThresholdReadout P (r n) (ν.restrict (C n)) =
      Measure.sum (fun m => principalThresholdReadout P (r n) ((ν.restrict (C n)).restrict (D m))) :=
    principalThresholdReadout_split P _ _
      ((threshold_restrict_subset_ac_row P (r n) hν (hC n) (thresholdPastingCells_subset r n)).trans
        Measure.restrict_le_self.absolutelyContinuous)
      D hD (thresholdPastingCells_disjoint s) (thresholdCovered.mono hs Measure.restrict_le_self.absolutelyContinuous)
  have h₂ (m : ℕ) : principalThresholdReadout P (s m) (ν.restrict (D m)) =
      Measure.sum (fun n => principalThresholdReadout P (s m) ((ν.restrict (D m)).restrict (C n))) :=
    principalThresholdReadout_split P _ _
      ((threshold_restrict_subset_ac_row P (s m) hν (hD m) (thresholdPastingCells_subset s m)).trans
        Measure.restrict_le_self.absolutelyContinuous)
      C hC (thresholdPastingCells_disjoint r) (thresholdCovered.mono hr Measure.restrict_le_self.absolutelyContinuous)
  have h₃ (n m : ℕ) : principalThresholdReadout P (r n) ((ν.restrict (C n)).restrict (D m)) =
      principalThresholdReadout P (s m) ((ν.restrict (D m)).restrict (C n)) := by
    have e₁ : (ν.restrict (C n)).restrict (D m)=ν.restrict (C n∩D m) := by
      rw [Measure.restrict_restrict (hD m),inter_comm]
    have e₂ : (ν.restrict (D m)).restrict (C n)=ν.restrict (C n∩D m) :=
      Measure.restrict_restrict (hC n)
    rw [e₁,e₂]
    exact principalThresholdReadout_localAgree P (r n) (s m) ((hC n).inter (hD m))
      (inter_subset_left.trans (thresholdPastingCells_subset r n))
      (inter_subset_right.trans (thresholdPastingCells_subset s m)) _
      (threshold_restrict_subset_ac_row P (r n) hν ((hC n).inter (hD m))
        (inter_subset_left.trans (thresholdPastingCells_subset r n)))
  ext1 E hE
  change (Measure.sum (fun n => principalThresholdReadout P (r n) (ν.restrict (C n)))) E =
    (Measure.sum (fun m => principalThresholdReadout P (s m) (ν.restrict (D m)))) E
  simp_rw [Measure.sum_apply _ hE, h₁, h₂, Measure.sum_apply _ hE, h₃]
  exact ENNReal.tsum_comm

theorem thresholdReadoutUsing_mass (r : ℕ→I) (ν : Measure (ThresholdCube I))
    [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (thresholdExperiment P) ν)
    (hr : thresholdCovered r ν) : thresholdReadoutUsing P r ν univ=ν univ := by
  unfold thresholdReadoutUsing
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have he (n : ℕ) : principalThresholdReadout P (r n) (ν.restrict (thresholdPastingCells r n)) univ=
      ν.restrict (thresholdPastingCells r n) univ :=
    principalThresholdReadout_mass P (r n)
      ((threshold_restrict_subset_ac_row P (r n) hν (thresholdPastingCells_measurable r n)
        (thresholdPastingCells_subset r n)).trans Measure.restrict_le_self.absolutelyContinuous)
  simp_rw [he]
  rw [← Measure.sum_apply _ MeasurableSet.univ,
    ← Measure.restrict_iUnion (thresholdPastingCells_disjoint r) (thresholdPastingCells_measurable r),hr]

theorem thresholdReadoutUsing_mem (r : ℕ→I) (ν : Measure (ThresholdCube I)) :
    CountablyGeneratedAC P (thresholdReadoutUsing P r ν) := by
  refine ⟨range r,countable_range r,Measure.absolutelyContinuous_sum_left (fun n => ?_)⟩
  exact (principalThresholdReadout_le_row_null P (r n) _).trans
    ((Measure.le_sum (fun j : range r => P j) ⟨r n,mem_range_self n⟩).absolutelyContinuous)

theorem thresholdReadoutUsing_add (r : ℕ→I) (a b : Measure (ThresholdCube I))
    [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC (thresholdExperiment P) a)
    (hb : CountablyGeneratedAC (thresholdExperiment P) b) :
    thresholdReadoutUsing P r (a+b)=thresholdReadoutUsing P r a+thresholdReadoutUsing P r b := by
  have he (n : ℕ) (ν : Measure (ThresholdCube I)) (hν : CountablyGeneratedAC (thresholdExperiment P) ν) :
      ν.restrict (thresholdPastingCells r n) ≪ thresholdExperiment P (r n) :=
    (threshold_restrict_subset_ac_row P (r n) hν (thresholdPastingCells_measurable r n)
      (thresholdPastingCells_subset r n)).trans Measure.restrict_le_self.absolutelyContinuous
  ext1 E hE
  simp only [thresholdReadoutUsing,Measure.add_apply,Measure.sum_apply _ hE]
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [principalThresholdReadout_dual P (r n) _ (he n (a+b) (ha.add hb)) hE,
    principalThresholdReadout_dual P (r n) _ (he n a ha) hE,
    principalThresholdReadout_dual P (r n) _ (he n b hb) hE,
    Measure.restrict_add,lintegral_add_measure]

theorem thresholdReadoutUsing_smul (r : ℕ→I) (ν : Measure (ThresholdCube I))
    [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (thresholdExperiment P) ν)
    (c : ℝ≥0) : thresholdReadoutUsing P r (c • ν)=c • thresholdReadoutUsing P r ν := by
  have he (n : ℕ) (a : Measure (ThresholdCube I)) (ha : CountablyGeneratedAC (thresholdExperiment P) a) :
      a.restrict (thresholdPastingCells r n) ≪ thresholdExperiment P (r n) :=
    (threshold_restrict_subset_ac_row P (r n) ha (thresholdPastingCells_measurable r n)
      (thresholdPastingCells_subset r n)).trans Measure.restrict_le_self.absolutelyContinuous
  have hsc : CountablyGeneratedAC (thresholdExperiment P) (c • ν) := hν.smul c
  ext1 E hE
  simp only [thresholdReadoutUsing,Measure.smul_apply,Measure.sum_apply _ hE]
  change _ = (c : ℝ≥0∞)*_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [principalThresholdReadout_dual P (r n) _ (he n (c • ν) hsc) hE,
    principalThresholdReadout_dual P (r n) _ (he n ν hν) hE,Measure.restrict_smul,lintegral_smul_measure]
  rfl

#print axioms thresholdReadoutUsing_congr
end GlobalThresholdChannel

section ExactUpperArrow
open Topology TopologicalSpace
open scoped Topology CompactlySupported
variable {I S : Type*} [MeasurableSpace S] [Nonempty I]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]

instance finiteStateBandPart_finite (a : Measure (ThresholdCube I)) [IsFiniteMeasure a] :
    IsFiniteMeasure (finiteBandPart (thresholdExperiment P) a) :=
  isFiniteMeasure_of_le _ (finiteBandPart_le _ _)

theorem finiteStateBandPart_eq {ν : Measure (ThresholdCube I)} [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC (thresholdExperiment P) ν) : finiteBandPart (thresholdExperiment P) ν=ν :=
  le_antisymm (finiteBandPart_le _ _) (finiteBandPart_greatest _ hν le_rfl)

noncomputable def thresholdReadout (ν : Measure (ThresholdCube I)) [IsFiniteMeasure ν] : Measure S :=
  thresholdReadoutUsing P (exists_thresholdPasting_cover P (finiteBandPart_mem (thresholdExperiment P) ν)).choose
    (finiteBandPart (thresholdExperiment P) ν)

theorem thresholdReadout_eq_using (ν : Measure (ThresholdCube I)) [IsFiniteMeasure ν] (r : ℕ→I)
    (hr : thresholdCovered r (finiteBandPart (thresholdExperiment P) ν)) :
    thresholdReadout P ν=thresholdReadoutUsing P r (finiteBandPart (thresholdExperiment P) ν) :=
  thresholdReadoutUsing_congr P _ _ _ (finiteBandPart_mem _ _)
    (exists_thresholdPasting_cover P (finiteBandPart_mem (thresholdExperiment P) ν)).choose_spec hr

theorem thresholdReadout_mass (ν : Measure (ThresholdCube I)) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC (thresholdExperiment P) ν) : thresholdReadout P ν univ=ν univ := by
  unfold thresholdReadout
  rw [thresholdReadoutUsing_mass P _ _ (finiteBandPart_mem _ _)
      (exists_thresholdPasting_cover P (finiteBandPart_mem (thresholdExperiment P) ν)).choose_spec,
    finiteStateBandPart_eq P hν]

theorem thresholdReadout_row (i : I) : thresholdReadout P (thresholdExperiment P i)=P i := by
  let r : ℕ→I := fun _ => i
  have e : finiteBandPart (thresholdExperiment P) (thresholdExperiment P i)=thresholdExperiment P i :=
    finiteStateBandPart_eq P (CountablyGeneratedAC.generator _ _)
  have hcover : thresholdCovered r (thresholdExperiment P i) := by
    unfold thresholdCovered thresholdPastingCells
    rw [iUnion_disjointed]
    have he : (⋃ n : ℕ,coordUp (r n))=coordUp i := by
      change (⋃ _ : ℕ,coordUp i)=coordUp i
      exact iUnion_const (coordUp i)
    rw [he]
    exact thresholdSublaw_on_coord P i MeasurableSet.univ
  have heq : thresholdReadout P (thresholdExperiment P i)=
      thresholdReadoutUsing P r (thresholdExperiment P i) := by
    rw [thresholdReadout_eq_using P _ r (e.symm ▸ hcover),e]
  rw [heq,thresholdReadoutUsing,
    principalThresholdReadout_split P i (thresholdExperiment P i) Measure.AbsolutelyContinuous.rfl
      (thresholdPastingCells r) (thresholdPastingCells_measurable r) (thresholdPastingCells_disjoint r) hcover |>.symm]
  exact principalThresholdReadout_row P i

theorem thresholdReadout_add (a b : Measure (ThresholdCube I)) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    thresholdReadout P (a+b)=thresholdReadout P a+thresholdReadout P b := by
  let A := finiteBandPart (thresholdExperiment P) a
  let B := finiteBandPart (thresholdExperiment P) b
  have he : finiteBandPart (thresholdExperiment P) (a+b)=A+B := finiteBandPart_add _ _ _
  obtain ⟨r,hr⟩ := exists_thresholdPasting_cover P (finiteBandPart_mem (thresholdExperiment P) (a+b))
  have ht : thresholdCovered r (A+B) := he ▸ hr
  have ha : thresholdCovered r A := ht.mono (Measure.le_add_right le_rfl).absolutelyContinuous
  have hb : thresholdCovered r B := ht.mono (Measure.le_add_left le_rfl).absolutelyContinuous
  rw [thresholdReadout_eq_using P _ r hr,thresholdReadout_eq_using P _ r ha,thresholdReadout_eq_using P _ r hb,he]
  exact thresholdReadoutUsing_add P r A B (finiteBandPart_mem _ _) (finiteBandPart_mem _ _)

theorem thresholdReadout_smul (c : ℝ≥0) (a : Measure (ThresholdCube I)) [IsFiniteMeasure a] :
    thresholdReadout P (c • a)=c • thresholdReadout P a := by
  obtain ⟨r,hr⟩ := exists_thresholdPasting_cover P (finiteBandPart_mem (thresholdExperiment P) a)
  have hs : thresholdCovered r (c • finiteBandPart (thresholdExperiment P) a) := by
    change (finiteBandPart (thresholdExperiment P) a).restrict (⋃ n,thresholdPastingCells r n)
      =finiteBandPart (thresholdExperiment P) a at hr
    change (c • finiteBandPart (thresholdExperiment P) a).restrict (⋃ n,thresholdPastingCells r n)
      =c • finiteBandPart (thresholdExperiment P) a
    rw [Measure.restrict_smul,hr]
  have he : finiteBandPart (thresholdExperiment P) (c • a)=c • finiteBandPart (thresholdExperiment P) a :=
    finiteBandPart_smul_nnreal _ _ _
  rw [thresholdReadout_eq_using P _ r (he.symm ▸ hs),thresholdReadout_eq_using P _ r hr,he,
    thresholdReadoutUsing_smul P r _ (finiteBandPart_mem _ _) c]

noncomputable def thresholdUpperArrow : PositiveBandArrow (thresholdExperiment P) P where
  map := thresholdReadout P
  add := thresholdReadout_add P
  smul := thresholdReadout_smul P
  finite := by
    intro ν _ hν
    exact ⟨(thresholdReadout_mass P ν hν).trans_lt (measure_lt_top _ _)⟩
  mem := by intro ν _ _; exact thresholdReadoutUsing_mem P _ _

#print axioms thresholdUpperArrow
#print axioms thresholdReadout_row
end ExactUpperArrow

section PositiveArrowSeries
variable {U V I : Type*} [MeasurableSpace U] [MeasurableSpace V]
variable (B : I→Measure U) (Q : I→Measure V)
variable (D : PositiveBandArrow B Q)
variable [∀ i,IsFiniteMeasure (B i)] [∀ i,IsFiniteMeasure (Q i)]
variable (hMass : ∀ (ν : Measure U) [IsFiniteMeasure ν],CountablyGeneratedAC B ν → D.map ν univ=ν univ)
include hMass

theorem positiveArrow_map_sum {J : Type*} (a : J→Measure U) [∀ n,IsFiniteMeasure (a n)]
    (ν : Measure U) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC B ν) (he : Measure.sum a=ν) :
    D.map ν=Measure.sum (fun n=>D.map (a n)) := by
  classical
  letI := D.finite ν hν
  have hle (n : J) : a n≤ν := he ▸ Measure.le_sum a n
  have hA (n : J) : CountablyGeneratedAC B (a n) := hν.mono (hle n)
  have hD : Measure.sum (fun n => D.map (a n))≤D.map ν := by
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.sum_apply _ hE,ENNReal.tsum_eq_iSup_sum]
    refine iSup_le (fun F => ?_)
    rw [← Measure.finsetSum_apply,← D.map_finset_sum_finite Q B]
    apply D.map_mono_finite Q B _ E
    rw [← he]
    apply Measure.le_iff.mpr
    intro C hC
    rw [Measure.finsetSum_apply,Measure.sum_apply _ hC]
    exact ENNReal.sum_le_tsum _
  letI : IsFiniteMeasure (Measure.sum (fun n=>D.map (a n))) := isFiniteMeasure_of_le _ hD
  apply Eq.symm
  apply Measure.eq_of_le_of_measure_univ_eq hD
  rw [Measure.sum_apply _ MeasurableSet.univ,hMass ν hν,← he,Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr (fun n => hMass _ (hA n))

def positiveReadoutMeasure (ν : Measure U) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC B ν)
    (E : Set V) (hE : MeasurableSet E) : Measure U :=
  Measure.ofMeasurable (fun C _ => D.map (ν.restrict C) E)
    (by rw [D.map_congr_finite Measure.restrict_empty,D.zero]; simp)
    (by
      intro C hC hd
      have he := (Measure.restrict_iUnion (μ := ν) hd hC).symm
      have hν' := hν.mono (show ν.restrict (⋃ n,C n)≤ν from Measure.restrict_le_self)
      exact (congrArg (fun m : Measure V => m E)
        (positiveArrow_map_sum B Q D hMass (fun n=>ν.restrict (C n)) _ hν' he)).trans
        (Measure.sum_apply _ hE))

theorem positiveReadoutMeasure_apply (ν : Measure U) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC B ν)
    (E : Set V) (hE : MeasurableSet E) {C : Set U} (hC : MeasurableSet C) :
    positiveReadoutMeasure B Q D hMass ν hν E hE C=D.map (ν.restrict C) E :=
  Measure.ofMeasurable_apply C hC

theorem positiveReadoutMeasure_le (ν : Measure U) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC B ν)
    (E : Set V) (hE : MeasurableSet E) : positiveReadoutMeasure B Q D hMass ν hν E hE≤ν := by
  apply Measure.le_iff.mpr
  intro C hC
  rw [positiveReadoutMeasure_apply B Q D hMass ν hν E hE hC]
  exact (measure_mono (subset_univ E)).trans_eq
    ((hMass (ν.restrict C) (hν.mono Measure.restrict_le_self)).trans (Measure.restrict_apply_univ C))

omit hMass in
theorem withDensity_realSimple (ν : Measure U) (f : SimpleFunc U ℝ≥0) :
    ν.withDensity (fun x => (f x:ℝ≥0∞))=∑ c∈f.range, c • ν.restrict (f ⁻¹' {c}) := by
  classical
  ext1 C hC
  rw [withDensity_apply _ hC,Measure.finsetSum_apply]
  let g := f.map ((↑) : ℝ≥0→ℝ≥0∞)
  change (∫⁻ x in C,g x ∂ν)=_
  rw [g.lintegral_eq_lintegral (ν.restrict C)]
  change (∑ z∈g.range,z * (ν.restrict C) (g ⁻¹' {z}))=_
  rw [show g.range=f.range.image ((↑) : ℝ≥0→ℝ≥0∞) by
    simp [g, SimpleFunc.range_map],Finset.sum_image (fun (x : ℝ≥0) _ y _ (h : (x:ℝ≥0∞)=(y:ℝ≥0∞)) => ENNReal.coe_injective h)]
  apply Finset.sum_congr rfl
  intro c hc
  have hPre : g ⁻¹' {(c:ℝ≥0∞)} = f ⁻¹' {c} := by
    ext x
    simp [g,SimpleFunc.coe_map]
  rw [hPre,Measure.smul_apply,Measure.restrict_apply (f.measurableSet_preimage _),Measure.restrict_apply hC,
    inter_comm]
  rfl

theorem positiveReadoutMeasure_lintegral (ν : Measure U) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC B ν)
    {f : U→ℝ≥0∞} (hf : Measurable f) [IsFiniteMeasure (ν.withDensity f)] (E : Set V)
    (hE : MeasurableSet E) :
    D.map (ν.withDensity f) E=∫⁻ x,f x ∂positiveReadoutMeasure B Q D hMass ν hν E hE := by
  classical
  let s := SimpleFunc.eapproxDiff f
  let a (n : ℕ) := ν.withDensity (fun x => (s n x:ℝ≥0∞))
  have hA (n : ℕ) : a n≤ν.withDensity f := by
    apply withDensity_mono
    exact Eventually.of_forall fun x => by
      rw [← SimpleFunc.tsum_eapproxDiff f hf x]
      exact ENNReal.le_tsum (f := fun k => (s k x:ℝ≥0∞)) n
  letI (n : ℕ) : IsFiniteMeasure (a n) := isFiniteMeasure_of_le _ (hA n)
  have hSum : Measure.sum a=ν.withDensity f := by
    have hs : (∑' n,fun x => (s n x:ℝ≥0∞))=f := by
      funext x
      rw [Pi.tsum_apply (Pi.summable.mpr fun _=>ENNReal.summable),SimpleFunc.tsum_eapproxDiff f hf]
    rw [← withDensity_tsum (fun n => (s n).measurable.coe_nnreal_ennreal),hs]
  have hMem := (withDensity_absolutelyContinuous ν f).trans
    (show ν≪_ from hν.choose_spec.2)
  have hMem' : CountablyGeneratedAC B (ν.withDensity f) := ⟨hν.choose,hν.choose_spec.1,hMem⟩
  have he (n : ℕ) :
      D.map (a n) E=∫⁻ x,(s n x:ℝ≥0∞) ∂positiveReadoutMeasure B Q D hMass ν hν E hE := by
    let t := s n
    let g := t.map ((↑) : ℝ≥0→ℝ≥0∞)
    let b (c : ℝ≥0) := c • ν.restrict (t ⁻¹' {c})
    have e : a n=∑ c∈t.range,b c := withDensity_realSimple ν t
    rw [D.map_congr_finite e,D.map_finset_sum_finite Q B,Measure.finsetSum_apply]
    change _=∫⁻ x,g x ∂positiveReadoutMeasure B Q D hMass ν hν E hE
    rw [g.lintegral_eq_lintegral (positiveReadoutMeasure B Q D hMass ν hν E hE)]
    change _=(∑ z∈g.range,z * positiveReadoutMeasure B Q D hMass ν hν E hE (g ⁻¹' {z}))
    rw [show g.range=t.range.image ((↑) : ℝ≥0→ℝ≥0∞) by
      simp [g, SimpleFunc.range_map],Finset.sum_image (fun (x : ℝ≥0) _ y _ (h : (x:ℝ≥0∞)=(y:ℝ≥0∞)) => ENNReal.coe_injective h)]
    apply Finset.sum_congr rfl
    intro c hc
    have hPre : g ⁻¹' {(c:ℝ≥0∞)} = t ⁻¹' {c} := by
      ext x
      simp [g,SimpleFunc.coe_map]
    rw [hPre,positiveReadoutMeasure_apply B Q D hMass ν hν E hE (t.measurableSet_preimage _)]
    change (D.map (c • ν.restrict (t ⁻¹' {c}))) E=_
    rw [D.smul,Measure.smul_apply]
    rfl
  rw [positiveArrow_map_sum B Q D hMass a _ hMem' hSum,Measure.sum_apply _ hE]
  simp_rw [he]
  rw [← lintegral_tsum (fun n => (s n).measurable.coe_nnreal_ennreal.aemeasurable)]
  exact lintegral_congr (fun x => SimpleFunc.tsum_eapproxDiff f hf x)

#print axioms positiveReadoutMeasure_lintegral
end PositiveArrowSeries

section UpperChannelUniqueness
open Topology TopologicalSpace
open scoped Topology CompactlySupported
variable {I S : Type*} [MeasurableSpace S] [Nonempty I]
attribute [local instance] thresholdCubeBorel
local instance : BorelSpace (ThresholdCube I) := ⟨rfl⟩
variable (P : I→Measure S) [∀ i,IsFiniteMeasure (P i)]

theorem stateMeet_pair (Q : I→Measure S) (i j : I) [DecidableEq I] :
    stateMeet Q ({i,j} : Finset I) ⟨i,Finset.mem_insert_self i _⟩=Q i⊓Q j := by
  unfold stateMeet
  rw [Finset.inf'_insert (Finset.singleton_nonempty j)]
  simp


theorem thresholdExperiment_probability (i : I) [∀ i,IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure (thresholdExperiment P i) :=
  ⟨(thresholdSublaw_mass P i MeasurableSet.univ).trans (show P i univ=1 from measure_univ)⟩

/-- The prescribed finite positive-cylinder masses and the own-coordinate
carrier determine the actual full-Borel Radon threshold law. -/
theorem thresholdExperiment_canonical (i : I) (a : Measure (ThresholdCube I))
    [IsFiniteMeasure a] [a.Regular] (ha : a.restrict (coordUp i)=a)
    (h : ∀ (F : Finset I) (hi : i∈F),a (cubeUpAll F)=stateMeet P F ⟨i,hi⟩ univ) :
    a=thresholdExperiment P i := by
  classical
  apply cubeLaw_eq_of_positive_moments
  intro F
  calc
    a (cubeUpAll F)=a (cubeUpAll (insert i F)) := by
      rw [cubeUpAll_insert,← Measure.restrict_apply (cubeUpAll_clopen F).1.measurableSet,ha]
    _=stateMeet P (insert i F) ⟨i,Finset.mem_insert_self i F⟩ univ :=
      h _ (Finset.mem_insert_self i F)
    _=thresholdExperiment P i (cubeUpAll F) :=
      (thresholdSublaw_upAny P i F MeasurableSet.univ).symm

#print axioms thresholdExperiment_canonical

theorem thresholdExperiment_meet_mass (F : Finset I) (hF : F.Nonempty) :
    stateMeet (thresholdExperiment P) F hF univ=stateMeet P F hF univ := by
  rcases hF with ⟨i,hi⟩
  rw [stateMeet_threshold P F hi,Measure.restrict_apply_univ]
  exact thresholdSublaw_upAll P F hi MeasurableSet.univ

theorem thresholdMeet_insert (i : I) (F : Finset I) [DecidableEq I] :
    stateMeet (thresholdExperiment P) (insert i F) ⟨i,Finset.mem_insert_self i F⟩=
      (thresholdExperiment P i).restrict (cubeUpAll F) := by
  rw [stateMeet_threshold P _ (Finset.mem_insert_self i F),cubeUpAll_insert]
  rw [← Measure.restrict_restrict (cubeUpAll_clopen F).1.measurableSet]
  rw [show (thresholdExperiment P i).restrict (coordUp i)=thresholdExperiment P i from
    thresholdSublaw_on_coord P i MeasurableSet.univ]

variable (D : PositiveBandArrow (thresholdExperiment P) P)
variable (hRow : ∀ i,D.map (thresholdExperiment P i)=P i)
variable (hMass : ∀ (ν : Measure (ThresholdCube I)) [IsFiniteMeasure ν],
  CountablyGeneratedAC (thresholdExperiment P) ν → D.map ν univ=ν univ)
include hRow hMass

theorem thresholdArrow_readoutMeasure (i : I) (E : Set S) (hE : MeasurableSet E) :
    positiveReadoutMeasure (thresholdExperiment P) P D hMass (thresholdExperiment P i)
      (CountablyGeneratedAC.generator _ _) E hE=thresholdSublaw P i E := by
  classical
  let b := positiveReadoutMeasure (thresholdExperiment P) P D hMass (thresholdExperiment P i)
    (CountablyGeneratedAC.generator _ _) E hE
  have hb : b≤thresholdExperiment P i :=
    positiveReadoutMeasure_le (thresholdExperiment P) P D hMass _ (CountablyGeneratedAC.generator _ _) E hE
  letI : IsFiniteMeasure b := isFiniteMeasure_of_le _ hb
  letI : b.Regular := ordinary_finite_regular_of_ac hb.absolutelyContinuous
  change b=_
  apply cubeLaw_eq_of_positive_moments
  intro F
  unfold b
  rw [positiveReadoutMeasure_apply (thresholdExperiment P) P D hMass _ (CountablyGeneratedAC.generator _ _) E hE
    (cubeUpAll_clopen F).1.measurableSet]
  have he : ∀ i j, (thresholdExperiment P i⊓thresholdExperiment P j) univ=(P i⊓P j) univ := by
    intro i j
    rw [← stateMeet_pair (thresholdExperiment P) i j,← stateMeet_pair P i j]
    exact thresholdExperiment_meet_mass P _ _
  have hMap := positiveArrow_finite_meet P (thresholdExperiment P) D hRow hMass he
    (insert i F) ⟨i,Finset.mem_insert_self i F⟩
  letI : IsFiniteMeasure (stateMeet (thresholdExperiment P) (insert i F) ⟨i,Finset.mem_insert_self i F⟩) :=
    isFiniteMeasure_of_le _ (stateMeet_le _ _ ⟨i,Finset.mem_insert_self i F⟩ (Finset.mem_insert_self i F))
  have hn := D.map_congr_finite (thresholdMeet_insert P i F)
  rw [← hn,hMap,thresholdSublaw_upAny P i F hE]

theorem thresholdArrow_agrees_principal (i : I) (ν : Measure (ThresholdCube I)) [IsFiniteMeasure ν]
    (hν : ν≪thresholdExperiment P i) :
    D.map ν=principalThresholdReadout P i ν := by
  ext1 E hE
  let f := ν.rnDeriv (thresholdExperiment P i)
  have hRep : (thresholdExperiment P i).withDensity f=ν := Measure.withDensity_rnDeriv_eq _ _ hν
  letI : IsFiniteMeasure ((thresholdExperiment P i).withDensity f) := hRep.symm ▸ inferInstance
  rw [← D.map_congr_finite hRep,
    positiveReadoutMeasure_lintegral (thresholdExperiment P) P D hMass (thresholdExperiment P i)
      (CountablyGeneratedAC.generator _ _) (Measure.measurable_rnDeriv _ _) E hE,
    thresholdArrow_readoutMeasure P D hRow hMass i E hE,principalThresholdReadout_eval P i ν hE]

theorem thresholdArrow_unique_positive (ν : Measure (ThresholdCube I)) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC (thresholdExperiment P) ν) : D.map ν=thresholdReadout P ν := by
  obtain ⟨r,hr⟩ := exists_thresholdPasting_cover P hν
  have e : finiteBandPart (thresholdExperiment P) ν=ν := finiteStateBandPart_eq P hν
  rw [thresholdReadout_eq_using P ν r (e.symm ▸ hr),e,thresholdReadoutUsing]
  let a (n : ℕ) := ν.restrict (thresholdPastingCells r n)
  have hsum : Measure.sum a=ν := by
    rw [← Measure.restrict_iUnion (thresholdPastingCells_disjoint r) (thresholdPastingCells_measurable r),hr]
  rw [positiveArrow_map_sum (thresholdExperiment P) P D hMass a ν hν hsum]
  congr 1
  funext n
  exact thresholdArrow_agrees_principal P D hRow hMass (r n) (a n)
    ((threshold_restrict_subset_ac_row P (r n) hν (thresholdPastingCells_measurable r n)
      (thresholdPastingCells_subset r n)).trans Measure.restrict_le_self.absolutelyContinuous)

omit hRow hMass

theorem signedThresholdChannel_own :
    ∃! L : signedGeneratedBand (thresholdExperiment P) →ₗ[ℝ] signedGeneratedBand P,
      SignedMassLeftInverse P (thresholdExperiment P) L := by
  let A := thresholdUpperArrow P
  have hAm : ∀ (ν : Measure (ThresholdCube I)) [IsFiniteMeasure ν],
      CountablyGeneratedAC (thresholdExperiment P) ν → A.map ν univ=ν univ :=
    thresholdReadout_mass P
  refine ⟨A.toSignedLinear,⟨A.toSignedLinear_positive,A.toSignedLinear_mass hAm,?_⟩,?_⟩
  · intro i
    let hG := CountablyGeneratedAC.generator (thresholdExperiment P) i
    letI := A.finite _ hG
    exact (A.signedVal_positive (thresholdExperiment P i) hG).trans
      (finite_signed_conversion_congr (thresholdReadout_row P i))
  · intro L hL
    rw [← signedBandArrow_toSignedLinear L hL.positive]
    apply bandLinear_ext_on_positive
    intro ν hfin hν
    let D := signedBandArrow L hL.positive
    have he := thresholdArrow_unique_positive P D (signedMassLeftInverse_arrow_row L hL)
      (signedMassLeftInverse_arrow_mass L hL) ν hν
    apply Subtype.ext
    change D.signedVal _=A.signedVal _
    letI : IsFiniteMeasure (D.map ν) := D.finite ν hν
    letI : IsFiniteMeasure (A.map ν) := A.finite ν hν
    rw [D.signedVal_positive ν hν,A.signedVal_positive ν hν]
    exact finite_signed_conversion_congr he

theorem signedThresholdChannel_transport (T : I→Measure (ThresholdCube I)) [∀ i,IsFiniteMeasure (T i)]
    (hT : T=thresholdExperiment P) :
    ∃! L : signedGeneratedBand T →ₗ[ℝ] signedGeneratedBand P,SignedMassLeftInverse P T L := by
  subst T
  exact signedThresholdChannel_own P

/-- Chapter 12, Lemma 12.1.1: an arbitrary-state experiment with the same finite
nonempty meet masses receives one and only one positive mass-preserving real
linear operator from the full threshold experiment, on the actual generated
signed measure bands. The outcome spaces of both experiments are arbitrary. -/
theorem printed_overlap_determines_upper_channel {T : Type*} [MeasurableSpace T]
    (Q : I→Measure T) [∀ i,IsProbabilityMeasure (P i)] [∀ i,IsProbabilityMeasure (Q i)]
    (h : ∀ (F : Finset I) (hF : F.Nonempty),stateMeet P F hF univ=stateMeet Q F hF univ) :
    ∃! L : signedGeneratedBand (thresholdExperiment P) →ₗ[ℝ] signedGeneratedBand Q,
      SignedMassLeftInverse Q (thresholdExperiment P) L :=
  signedThresholdChannel_transport Q _ (thresholdExperiment_same_of_profile P Q h)

#print axioms printed_overlap_determines_upper_channel
end UpperChannelUniqueness

end
end InvariantsAndUniversality.MeasureGeometry
