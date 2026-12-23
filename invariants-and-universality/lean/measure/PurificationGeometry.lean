module
public import BestApproximations
public import PackingFiniteAndAtomic
public import Concentration
import all BestApproximations
import all PackingFiniteAndAtomic
public section
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 700000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

def TraceNullEvent (P : Y→Measure S) (p : S→X) (C : Set S) : Prop :=
  MeasurableSet C ∧ ∀ j : TraceLiftIndex P p, P j.1 C=0

def TraceNullLaw (P : Y→Measure S) (p : S→X) (ρ : Measure S) : Prop :=
  ∀ C, TraceNullEvent P p C → ρ C=0

theorem traceNullEvent_countable_union {I : Type*} [Countable I] (C : I→Set S)
    (hC : ∀ i, TraceNullEvent P p (C i)) :
    TraceNullEvent P p (⋃ i, C i) :=
  ⟨MeasurableSet.iUnion (fun i => (hC i).1),fun j => measure_iUnion_null fun i => (hC i).2 j⟩

theorem traceNullEvent_diff {C D : Set S}
    (hC : TraceNullEvent P p C) (hD : MeasurableSet D) :
    TraceNullEvent P p (C\D) :=
  ⟨hC.1.diff hD,fun j => measure_mono_null sdiff_subset (hC.2 j)⟩

theorem traceBand_traceNullLaw (ρ : Measure S)
    (hρ : CountablyGeneratedAC (traceLift P p) ρ) : TraceNullLaw P p ρ := by
  intro C hC
  obtain ⟨J,hJ,hAC⟩ := hρ
  letI : Countable J := hJ.to_subtype
  apply hAC
  rw [Measure.sum_apply _ hC.1,ENNReal.tsum_eq_zero]
  exact fun j => hC.2 j.1

/-- The essential union is taken among actual original measurable null
events and depends on the tested physical measure, not one common carrier. -/
theorem traceNullEvent_maximal (ρ : Measure S) [IsFiniteMeasure ρ] :
    ∃ N, TraceNullEvent P p N ∧ ∀ C, TraceNullEvent P p C → ρ (C\N)=0 := by
  let T := {C : Set S // TraceNullEvent P p C}
  obtain ⟨J,hJ,hV⟩ := finiteMeasure_countable_essential_cover ρ (fun C : T => C.1)
    (fun C => C.2.1)
  letI : Countable J := hJ.to_subtype
  exact ⟨⋃ C : J, C.1.1,traceNullEvent_countable_union _ (fun C => C.1.2),
    fun C hC => hV ⟨C,hC⟩⟩

theorem overlapDistance_test_null (ρ η : Measure S) [IsFiniteMeasure ρ]
    {N : Set S} (hN : MeasurableSet N) (hη : η N=0) :
    ρ.real N ≤ overlapDistance ρ η := by
  let τ := ρ⊓η
  have hτ : τ N=0 := le_antisymm ((inf_le_right : τ≤η) N |>.trans_eq hη) bot_le
  have hSplit : ∀ z : Measure S, z N + z Nᶜ=z univ := fun z => by
    rw [← measure_union disjoint_compl_right hN.compl,union_compl_self]
  have ht : τ univ=τ Nᶜ := by simpa [hτ] using (hSplit τ).symm
  have hle : τ univ≤ρ Nᶜ := ht.trans_le ((inf_le_left : τ≤ρ) Nᶜ)
  have hm := congrArg ENNReal.toReal (hSplit ρ)
  rw [ENNReal.toReal_add (measure_ne_top ρ N) (measure_ne_top ρ Nᶜ)] at hm
  have hleR := ENNReal.toReal_mono (measure_ne_top ρ Nᶜ) hle
  change (ρ N).toReal≤(ρ univ).toReal-(τ univ).toReal
  linarith

include hp hP hFull in
theorem nearest_traceNullLaw (e₀ : TraceLiftIndex P p) (i : Y) :
    ∃ N, TraceNullEvent P p N ∧
      (∀ C, TraceNullEvent P p C → P i C≤P i N ∧ P i (C\N)=0) ∧
      ∃ k, TraceNullLaw P p (P k) ∧ overlapDistance (P i) (P k)=(P i).real N ∧
        ∀ j, TraceNullLaw P p (P j) →
          overlapDistance (P i) (P k)≤overlapDistance (P i) (P j) := by
  obtain ⟨N,hN,hMax⟩ := traceNullEvent_maximal (P := P) (p := p) (P i)
  refine ⟨N,hN,fun C hC => ?_,?_⟩
  · have hm := measure_sdiff_add_inter (μ := P i) C hN.1
    rw [hMax C hC,zero_add] at hm
    exact ⟨hm.symm.trans_le (measure_mono inter_subset_right),hMax C hC⟩
  let a := (P i).restrict Nᶜ
  let r := (P i).restrict N
  let b := baseDensityRow p μ (P e₀.1) (r.map p)
  have ha : TraceNullLaw P p a := fun C hC => by
    rw [Measure.restrict_apply hC.1]
    exact hMax C hC
  have hb : TraceNullLaw P p b := fun C hC => baseDensityRow_AC p μ (P e₀.1) (r.map p) (hC.2 e₀)
  have hm : a.map p+r.map p=μ := by
    rw [← Measure.map_add _ _ hp,Measure.restrict_compl_add_restrict hN.1,hP]
  have hbM : b.map p=r.map p := baseDensityRow_map hp (hP e₀.1)
    (by rw [← hm]; exact (Measure.le_add_left le_rfl).absolutelyContinuous)
  have hsum : (a+b).map p=μ := by rw [Measure.map_add _ _ hp,hbM,hm]
  letI : IsFiniteMeasure (a+b) := measure_solidHull_finite hp hsum.le
  obtain ⟨k,hk⟩ := hFull (a+b)
    (((CountablyGeneratedAC.generator P i).mono Measure.restrict_le_self).add
      ((CountablyGeneratedAC.generator P e₀.1).trans_ac (baseDensityRow_AC _ _ _ _))) hsum
  have hkN : TraceNullLaw P p (P k) := by
    intro C hC
    rw [hk,Measure.add_apply,ha C hC,hb C hC,zero_add]
  have hLow := overlapDistance_test_null (P i) (P k) hN.1 (hkN N hN)
  have hMeet : a≤P i⊓P k := le_inf Measure.restrict_le_self
    (hk.symm ▸ Measure.le_add_right le_rfl)
  have hUpper : overlapDistance (P i) (P k)≤(P i).real N := by
    have hle := ENNReal.toReal_mono (measure_ne_top (P i⊓P k) univ) (hMeet univ)
    have hsplit := congrArg (fun z : Measure S => (z univ).toReal)
      (Measure.restrict_compl_add_restrict (μ := P i) hN.1)
    rw [Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.restrict_apply MeasurableSet.univ,univ_inter] at hsplit
    change overlapDistance (P i) (P k)≤(P i N).toReal
    unfold overlapDistance
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter] at hsplit
    have haR : a univ=P i Nᶜ := by simp [a]
    rw [haR] at hle
    linarith
  have hd := le_antisymm hUpper hLow
  exact ⟨k,hkN,hd,fun j hj => hd ▸ overlapDistance_test_null (P i) (P j) hN.1 (hj N hN)⟩

#print axioms traceNullEvent_maximal
#print axioms nearest_traceNullLaw
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp in
theorem traceAvailability_complement_is_null {C : Set S} (hC : MeasurableSet C)
    {A : Set X} (hA : ConditionalAvailability (traceLift P p) p μ C A) :
    TraceNullEvent P p (C\p ⁻¹' A) := by
  refine ⟨hC.diff (hp hA.measurable),fun e => ?_⟩
  have h := (hA.upper e) Aᶜ
  rw [Measure.map_apply hp hA.measurable.compl,Measure.restrict_apply (hp hA.measurable.compl),
    Measure.restrict_apply hA.measurable.compl,compl_inter_self,measure_empty] at h
  rw [sdiff_eq,← preimage_compl,inter_comm]
  exact nonpos_iff_eq_zero.mp h

include hp hP in
theorem traceAvailability_deficit_le (i : Y) {N : Set S}
    (hN : ∀ E, TraceNullEvent P p E → P i (E\N)=0) {C : Set S} (hC : MeasurableSet C)
    {A : Set X} (hA : ConditionalAvailability (traceLift P p) p μ C A) :
    (P i).real C-μ.real A≤(P i).real N := by
  let E := C\p ⁻¹' A
  have hE := traceAvailability_complement_is_null hp hC hA
  have h1 := measure_sdiff_add_inter (μ := P i) E (measurableSet_toMeasurable (P i) N)
  have h2 : P i E ≤ P i N := by
    have hz : P i (E\toMeasurable (P i) N)=0 :=
      measure_mono_null (sdiff_subset_sdiff_right (subset_toMeasurable _ _)) (hN E hE)
    rw [hz,zero_add] at h1
    calc
      P i E = P i (E∩toMeasurable (P i) N) := h1.symm
      _ ≤ P i (toMeasurable (P i) N) := measure_mono inter_subset_right
      _ = P i N := measure_toMeasurable _
  have hM : P i (C∩p ⁻¹' A)≤μ A := by
    have h := measure_mono (μ := P i) (inter_subset_right : C∩p ⁻¹' A ⊆ p ⁻¹' A)
    rw [← Measure.map_apply hp hA.measurable,hP] at h
    exact h
  have hs := congrArg ENNReal.toReal (measure_sdiff_add_inter (μ := P i) C (hp hA.measurable))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hs
  have h2' := ENNReal.toReal_mono (measure_ne_top (P i) N) h2
  have hM' := ENNReal.toReal_mono (measure_ne_top μ A) hM
  change (P i C).toReal-(μ A).toReal≤(P i N).toReal
  change (P i E).toReal+(P i (C∩p ⁻¹' A)).toReal=(P i C).toReal at hs
  linarith

theorem traceNullEvent_emptyAvailability {N : Set S} (hN : TraceNullEvent P p N) :
    ConditionalAvailability (traceLift P p) p μ N ∅ := by
  refine ⟨MeasurableSet.empty,fun e => ?_,?_⟩
  · have hzero : (P e.1).restrict N=0 := Measure.restrict_eq_zero.mpr (hN.2 e)
    rw [show traceLift P p e=P e.1 from rfl,hzero,Measure.map_zero,Measure.restrict_empty]
  · exact ⟨0,⟨CountablyGeneratedAC.zero _,by rw [Measure.map_zero,Measure.restrict_empty]⟩,by simp⟩

include hp hP hFull in
theorem nearest_traceNullLaw_with_deficit (e₀ : TraceLiftIndex P p) (i : Y) :
    ∃ N, TraceNullEvent P p N ∧ ∃ k, TraceNullLaw P p (P k) ∧
      overlapDistance (P i) (P k)=(P i).real N ∧
      (∀ j, TraceNullLaw P p (P j) →
        overlapDistance (P i) (P k)≤overlapDistance (P i) (P j)) ∧
      IsGreatest {v : ℝ | ∃ C A, MeasurableSet C ∧
        ConditionalAvailability (traceLift P p) p μ C A ∧
        v=(P i).real C-μ.real A} ((P i).real N) := by
  obtain ⟨N,hN,hmax,k,hk,hd,hmin⟩ := nearest_traceNullLaw hp hP hFull e₀ i
  refine ⟨N,hN,k,hk,hd,hmin,?_⟩
  constructor
  · exact ⟨N,∅,hN.1,traceNullEvent_emptyAvailability (μ := μ) hN,by simp [Measure.real]⟩
  · rintro v ⟨C,A,hC,hA,rfl⟩
    apply traceAvailability_deficit_le hp hP i _ hC hA
    exact fun E hE => (hmax E hE).2

#print axioms nearest_traceNullLaw_with_deficit
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology SignedVariation
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 700000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem traceNullLaw_match_original_partition {I : Type*} [Countable I]
    (i : Y) (hi : TraceNullLaw P p (P i))
    (C : MeasureCellPartition (Set.univ : Set S) I) :
    ∃ j, CountablyGeneratedAC (traceLift P p) (P j) ∧
      ∀ a, ((P j).restrict (C.cells a)).map p=((P i).restrict (C.cells a)).map p := by
  let G := traceLift P p
  let T := {j : Y // CountablyGeneratedAC G (P j)}
  let Q (j : T) := P j.1
  letI (j : T) : IsFiniteMeasure (Q j) := inferInstanceAs (IsFiniteMeasure (P j.1))
  have hQ (j : T) : (Q j).map p=μ := hP j.1
  have hQFull : GeneratedCompleteLiftFamily Q p μ := by
    intro v _ hv hm
    have hv' := hv.of_generators (fun j : T => j.2)
    obtain ⟨j,hj⟩ := hFull v (hv'.of_generators (fun e => CountablyGeneratedAC.generator P e.1)) hm
    exact ⟨⟨j,hj ▸ hv'⟩,hj⟩
  have hGA (e : TraceLiftIndex P p) : CountablyGeneratedAC Q (G e) :=
    CountablyGeneratedAC.generator Q ⟨e.1,CountablyGeneratedAC.generator G e⟩
  obtain ⟨A,hA⟩ := Classical.axiomOfChoice (fun a =>
    conditionalAvailability_exists G hp μ (fun e => hP e.1) (C.measurable a))
  have hZero (a : I) := traceAvailability_complement_is_null hp (C.measurable a) (hA a)
  have hsub (v : Measure S) (hm : v.map p=μ) (hW : TraceNullLaw P p v) (a : I) :
      (v.restrict (C.cells a)).map p≤μ.restrict (A a) := by
    let ρ := (v.restrict (C.cells a)).map p
    have hz : ρ (A a)ᶜ=0 := by
      unfold ρ
      rw [Measure.map_apply hp (hA a).measurable.compl,Measure.restrict_apply (hp (hA a).measurable.compl)]
      rw [preimage_compl,inter_comm,← Set.sdiff_eq]
      exact hW _ (hZero a)
    have hR := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)
    change ρ≤_
    rw [← hR]
    exact Measure.restrict_mono_measure ((Measure.map_mono Measure.restrict_le_self hp).trans_eq hm) _
  have hB (a : I) : ConditionalAvailability Q p μ (C.cells a) (A a) := by
    refine ⟨(hA a).measurable,fun j => hsub _ (hQ j) (traceBand_traceNullLaw _ j.2) a,?_⟩
    obtain ⟨ρ,hρ,hz⟩ := (hA a).realize
    exact ⟨ρ,⟨hρ.1.of_generators hGA,hρ.2⟩,hz⟩
  let γ (a : I) := ((P i).restrict (C.cells a)).map p
  have hsum : Measure.sum γ=μ := by
    rw [show Measure.sum γ=Measure.sum (fun a => ((P i).restrict (C.cells a)).map p) from rfl,
      ← Measure.map_sum hp.aemeasurable,← Measure.restrict_iUnion C.disjoint C.measurable,C.cover,
      Measure.restrict_univ,hP]
  obtain ⟨j,hj⟩ := (conditionalAvailability_partition Q hp μ hQ hQFull C.cells A
    C.measurable C.disjoint C.cover hB γ).2 ⟨hsum,fun a => hsub _ (hP i) hi a⟩
  exact ⟨j.1,j.2,hj⟩

/-- The finite Boolean partition of the original space generated by finitely
many original measurable events. No countable global testing field is used. -/
def finiteOriginalTestPartition {I : Type*} [Fintype I] (C : I→Set S)
    (hC : ∀ i, MeasurableSet (C i)) : MeasureCellPartition (univ : Set S) (I→Bool) := by
  classical
  let D (b : I→Bool) := ⋂ i, if b i then C i else (C i)ᶜ
  refine ⟨D,fun b => MeasurableSet.iInter (fun i => ?_),?_ ,?_⟩
  · by_cases h : b i = true
    · simpa [h] using hC i
    · simpa [h] using (hC i).compl
  · intro a b hab
    apply disjoint_left.mpr
    intro x ha hb
    apply hab
    funext i
    have ha' := mem_iInter.mp ha i
    have hb' := mem_iInter.mp hb i
    cases e : a i <;> cases f : b i <;> simp_all
  · apply eq_univ_of_forall
    intro x
    refine mem_iUnion.mpr ⟨fun i => decide (x∈C i), mem_iInter.mpr (fun i => ?_)⟩
    by_cases h : x∈C i <;> simp [h]

theorem finiteOriginalTestPartition_recovers {I : Type*} [Fintype I] (C : I→Set S)
    (hC : ∀ i, MeasurableSet (C i)) (ρ η : Measure S)
    (hMass : ∀ b, ρ ((finiteOriginalTestPartition C hC).cells b)=
      η ((finiteOriginalTestPartition C hC).cells b)) : ∀ i, ρ (C i)=η (C i) := by
  classical
  intro i
  let Q := finiteOriginalTestPartition C hC
  let T := {b : I→Bool // b i=true}
  have he : (⋃ b : T, Q.cells b.1)=C i := by
    ext x
    constructor
    · rintro h
      obtain ⟨b,hb⟩ := mem_iUnion.mp h
      have hbi := mem_iInter.mp hb i
      simpa [b.2] using hbi
    · intro hx
      let b : T := ⟨fun k => decide (x∈C k),by simpa using hx⟩
      refine mem_iUnion.mpr ⟨b,mem_iInter.mpr (fun k => ?_)⟩
      by_cases h : x∈C k <;> simp [b,h]
  have hd : Pairwise (onFun Disjoint (fun b : T => Q.cells b.1)) :=
    fun a b hab => Q.disjoint (fun h => hab (Subtype.ext h))
  rw [← he,measure_iUnion hd (fun b => Q.measurable b.1),
    measure_iUnion hd (fun b => Q.measurable b.1)]
  exact tsum_congr (fun b => hMass b.1)

include hp hP hFull in
theorem traceNullLaw_match_finite_measurable (i : Y) (hi : TraceNullLaw P p (P i))
    {I : Type*} [Fintype I] (C : I→Set S) (hC : ∀ i, MeasurableSet (C i)) :
    ∃ j, CountablyGeneratedAC (traceLift P p) (P j) ∧ ∀ a, P j (C a)=P i (C a) := by
  classical
  let Q := finiteOriginalTestPartition C hC
  obtain ⟨j,hj,he⟩ := traceNullLaw_match_original_partition hp hP hFull i hi Q
  refine ⟨j,hj,finiteOriginalTestPartition_recovers C hC (P j) (P i) ?_⟩
  intro b
  simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply MeasurableSet.univ,univ_inter] using
    congrArg (fun a : Measure X => a univ) (he b)

#print axioms traceNullLaw_match_original_partition
#print axioms traceNullLaw_match_finite_measurable
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology SignedVariation
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

abbrev OriginalMeasureEvent (S : Type*) [MeasurableSpace S] := {C : Set S // MeasurableSet C}

def originalSetwiseRead (ρ : Measure S) (C : OriginalMeasureEvent S) : ℝ := ρ.real C.1

def originalSignedRead (P : Y→Measure S) [∀ i, IsFiniteMeasure (P i)]
    (u : signedGeneratedBand P) (C : OriginalMeasureEvent S) : ℝ :=
  signedEventContinuousLinear C.2 u

theorem originalSignedRead_continuous :
    Continuous (originalSignedRead P) :=
  continuous_pi (fun C => (signedEventContinuousLinear C.2).continuous)

theorem originalSignedRead_physical (i : Y) :
    originalSignedRead P (signedPhysicalRow P i)=originalSetwiseRead (P i) := by
  funext C
  change ((P i).toSignedMeasure) C.1=(P i).real C.1
  exact Measure.toSignedMeasure_apply_measurable C.2

def originalSetwiseConvTrace (P : Y→Measure S) [∀ i, IsFiniteMeasure (P i)] (p : S→X) :
    Set (OriginalMeasureEvent S→ℝ) :=
  originalSignedRead P '' convexHull ℝ (tracePhysicalRows P p)

theorem originalSetwise_finite_agreement_closure {x : OriginalMeasureEvent S→ℝ}
    {A : Set (OriginalMeasureEvent S→ℝ)}
    (h : ∀ I : Finset (OriginalMeasureEvent S), ∃ y∈A, ∀ j∈I, y j=x j) :
    x∈closure A := by
  apply mem_closure_iff_nhds.mpr
  intro B hB
  rw [nhds_pi,Filter.mem_pi'] at hB
  obtain ⟨I,U,hU,hsub⟩ := hB
  obtain ⟨y,hy,heq⟩ := h I
  refine ⟨y,hsub ?_,hy⟩
  intro j hj
  rw [heq j hj]
  exact mem_of_mem_nhds (hU j)

include hp hP hFull in
theorem originalSetwiseConvTrace_elements (e₀ : TraceLiftIndex P p)
    {x : OriginalMeasureEvent S→ℝ} (hx : x∈originalSetwiseConvTrace P p) :
    ∃ j, CountablyGeneratedAC (traceLift P p) (P j) ∧ x=originalSetwiseRead (P j) := by
  obtain ⟨u,hu,rfl⟩ := hx
  have hu' : u∈traceBandPhysicalRows P p :=
    trace_normClosedConvexHull_eq_traceBandRows hp hP hFull e₀ ▸ subset_closure hu
  obtain ⟨j,hj,rfl⟩ := hu'
  exact ⟨j,hj,originalSignedRead_physical j⟩

include hp hP hFull in
theorem originalSetwiseConvTrace_net_iff (e₀ : TraceLiftIndex P p) (i : Y) :
    originalSetwiseRead (P i)∈closure (originalSetwiseConvTrace P p) ↔ TraceNullLaw P p (P i) := by
  constructor
  · intro hi C hC
    have hn : IsClosed {y : OriginalMeasureEvent S→ℝ | y ⟨C,hC.1⟩=0} :=
      isClosed_eq (continuous_apply _) continuous_const
    have hs : originalSetwiseConvTrace P p ⊆ {y | y ⟨C,hC.1⟩=0} := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := originalSetwiseConvTrace_elements hp hP hFull e₀ hx
      change (P j C).toReal=0
      rw [traceBand_traceNullLaw _ hj C hC,ENNReal.toReal_zero]
    have hh := (closure_minimal hs hn) hi
    change (P i C).toReal=0 at hh
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hh
  · intro hi
    let B := originalSignedRead P '' traceBandPhysicalRows P p
    have hB : originalSetwiseRead (P i)∈closure B := by
      apply originalSetwise_finite_agreement_closure
      intro I
      let C : I→Set S := fun a => a.1.1
      obtain ⟨j,hj,he⟩ := traceNullLaw_match_finite_measurable hp hP hFull i hi C (fun a => a.1.2)
      refine ⟨originalSetwiseRead (P j),⟨signedPhysicalRow P j,⟨j,hj,rfl⟩,
        originalSignedRead_physical j⟩,fun a ha => ?_⟩
      exact congrArg ENNReal.toReal (he ⟨a,ha⟩)
    have hsub : B⊆closure (originalSetwiseConvTrace P p) := by
      rw [show B=originalSignedRead P '' traceBandPhysicalRows P p from rfl,
        ← trace_normClosedConvexHull_eq_traceBandRows hp hP hFull e₀]
      exact image_closure_subset_closure_image originalSignedRead_continuous
    exact closure_minimal hsub isClosed_closure hB

theorem originalSetwiseSequence_in_traceBand (q : ℕ→Measure S) [∀ n, IsFiniteMeasure (q n)]
    {ρ : Measure S} [IsFiniteMeasure ρ] (hq : ∀ n, CountablyGeneratedAC (traceLift P p) (q n))
    (ht : Tendsto (fun n => originalSetwiseRead (q n)) atTop (𝓝 (originalSetwiseRead ρ))) :
    CountablyGeneratedAC (traceLift P p) ρ := by
  apply (CountablyGeneratedAC.sum hq).trans_ac
  intro C hC
  let A := toMeasurable (Measure.sum q) C
  have hm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hz : Measure.sum q A=0 := (measure_toMeasurable C).trans hC
  have hzq (n : ℕ) : q n A=0 :=
    le_antisymm ((Measure.le_sum q n) A |>.trans_eq hz) bot_le
  have ht' := (tendsto_pi_nhds.mp ht) ⟨A,hm⟩
  have he : (fun n => originalSetwiseRead (q n) ⟨A,hm⟩)=(fun _ => (0:ℝ)) := by
    funext n
    change (q n A).toReal=0
    rw [hzq,ENNReal.toReal_zero]
  rw [he] at ht'
  have hR : (ρ A).toReal=0 := tendsto_nhds_unique ht' tendsto_const_nhds
  exact measure_mono_null (subset_toMeasurable _ _)
    ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hR)

include hp hP hFull in
theorem originalSetwiseConvTrace_sequence_iff (e₀ : TraceLiftIndex P p) (i : Y) :
    originalSetwiseRead (P i)∈seqClosure (originalSetwiseConvTrace P p) ↔
      CountablyGeneratedAC (traceLift P p) (P i) := by
  constructor
  · rintro ⟨s,hs,ht⟩
    choose j hj hEq using fun n => originalSetwiseConvTrace_elements hp hP hFull e₀ (hs n)
    exact originalSetwiseSequence_in_traceBand (fun n => P (j n)) hj
      ((funext hEq : s=(fun n => originalSetwiseRead (P (j n)))) ▸ ht)
  · intro hi
    have h₁ : signedPhysicalRow P i ∈ closure (convexHull ℝ (tracePhysicalRows P p)) :=
      (trace_normClosedConvexHull_eq_traceBandRows hp hP hFull e₀).symm ▸ ⟨i,hi,rfl⟩
    rw [← seqClosure_eq_closure] at h₁
    obtain ⟨s,hs,ht⟩ := h₁
    refine ⟨originalSignedRead P ∘ s,fun n => mem_image_of_mem _ (hs n),?_⟩
    rw [← originalSignedRead_physical i]
    exact (originalSignedRead_continuous.tendsto _).comp ht

#print axioms originalSetwiseConvTrace_net_iff
#print axioms originalSetwiseConvTrace_sequence_iff
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem whole_base_partition_label {I : Type*} [Countable I]
    (A : MeasureCellPartition (univ : Set X) I) :
    ∃ f : X→I, ∀ j, f ⁻¹' {j}=A.cells j := by
  classical
  have h (x : X) : ∃ j, x∈A.cells j :=
    mem_iUnion.mp (A.cover.symm ▸ mem_univ x)
  let f (x : X) := Classical.choose (h x)
  have hf (x : X) : x∈A.cells (f x) := Classical.choose_spec (h x)
  refine ⟨f,fun j => Set.ext (fun x => ?_)⟩
  change f x=j ↔ x∈A.cells j
  exact ⟨fun he => he ▸ hf x,fun hx => by
    by_contra hne
    exact (disjoint_left.mp (A.disjoint hne)) (hf x) hx⟩

include hp hP hFull in
theorem tracePasting_partition_cuts {I : Type*} [Countable I]
    (A : MeasureCellPartition (univ : Set X) I) (e : I→TraceLiftIndex P p)
    (e₀ : TraceLiftIndex P p) :
    ∃ j : TraceLiftIndex P p, ∀ i,
      (P j.1).restrict (p ⁻¹' A.cells i)=(P (e i).1).restrict (p ⁻¹' A.cells i) := by
  classical
  obtain ⟨g,hg⟩ := whole_base_partition_label A
  obtain ⟨k,hk⟩ := exists_injective_nat I
  let F (n : ℕ) := if b : ∃ i,k i=n then e (Classical.choose b) else e₀
  let U (n : ℕ) := (k∘g) ⁻¹' {n}
  have he (i : I) : F (k i)=e i := by
    have h : ∃ j,k j=k i := ⟨i,rfl⟩
    rw [show F (k i)=e (Classical.choose h) from dite_eq_left h,hk (Classical.choose_spec h)]
  have hu (i : I) : U (k i)=A.cells i := by
    rw [← hg]
    ext x
    exact ⟨fun h => hk h,congrArg k⟩
  have hUm (n : ℕ) : MeasurableSet (U n) := by
    by_cases h : ∃ i,k i=n
    · obtain ⟨i,rfl⟩ := h
      rw [hu]
      exact A.measurable i
    · have e : U n=∅ := eq_empty_iff_forall_notMem.mpr fun x hx => h ⟨g x,hx⟩
      rw [e]
      exact MeasurableSet.empty
  obtain ⟨j,hj⟩ := countableTracePasting_exact hp hP hFull F (k∘g) (measurable_to_countable (fun x => hUm ((k∘g) x)))
  refine ⟨j,fun i => ?_⟩
  rw [hj,Measure.restrict_sum _ (hp (A.measurable i))]
  ext1 B hB
  rw [Measure.sum_apply _ hB,tsum_eq_single (k i)]
  · rw [show (k∘g) ⁻¹' {k i}=A.cells i from hu i,he,Measure.restrict_restrict_of_subset le_rfl]
  · intro l hl
    have hdis : Disjoint (p ⁻¹' U l) (p ⁻¹' A.cells i) := by
      rw [← hu i]
      exact disjoint_left.mpr fun x hl' hi => hl (hl'.symm.trans hi)
    rw [show (k∘g) ⁻¹' {l}=U l from rfl,Measure.restrict_restrict (hp (A.measurable i)),
      disjoint_iff_inter_eq_empty.mp hdis.symm,Measure.restrict_empty]
    rfl

include hp hP in
theorem traceEventMap_eq_base_restriction (e : TraceLiftIndex P p)
    {C : Set S} (hC : MeasurableSet C) :
    ∃ A, MeasurableSet A ∧ C =ᵐ[P e.1] p ⁻¹' A ∧
      ((P e.1).restrict C).map p=μ.restrict A := by
  obtain ⟨A,hA,he⟩ := e.2 C hC
  exact ⟨A,hA,he,by rw [Measure.restrict_congr_set he,← Measure.restrict_map hp hA,hP]⟩

include hp hP hFull in
theorem traceAvailability_extreme_attains (e₀ : TraceLiftIndex P p)
    {C : Set S} (hC : MeasurableSet C) :
    ∃ A, ConditionalAvailability (traceLift P p) p μ C A ∧
      ∃ e : TraceLiftIndex P p, ((P e.1).restrict C).map p=μ.restrict A := by
  classical
  choose D hD hE hMap using fun e : TraceLiftIndex P p => traceEventMap_eq_base_restriction hp hP e hC
  obtain ⟨J,hJ,hCover⟩ := finiteMeasure_countable_essential_cover μ D hD
  obtain ⟨g,hg⟩ := countable_subset_sequence_cover hJ e₀
  let V (n : ℕ) := D (g n)
  let U := ⋃ n,V n
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun n => hD (g n))
  have hSub (e : TraceLiftIndex P p) : μ (D e\U)=0 := by
    apply measure_mono_null _ (hCover e)
    apply sdiff_subset_sdiff_right
    rintro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨n,hn⟩ := hg j.2
    exact mem_iUnion.mpr ⟨n,show x∈D (g n) from hn.symm ▸ hj⟩
  have hu (e : TraceLiftIndex P p) : μ.restrict (D e)≤μ.restrict U := by
    have hr : (μ.restrict (D e)).restrict U=μ.restrict (D e) := by
      apply Measure.restrict_eq_self_of_ae_mem
      apply ae_iff.mpr
      change (μ.restrict (D e)) Uᶜ=0
      rw [Measure.restrict_apply hU.compl,inter_comm,← Set.sdiff_eq]
      exact hSub e
    rw [← hr]
    exact Measure.restrict_mono_measure Measure.restrict_le_self _
  let A : ℕ→Set X := fun i => Nat.rec Uᶜ (fun n _ => disjointed V n) i
  have hAm (n : ℕ) : MeasurableSet (A n) := by
    cases n with
    | zero => exact hU.compl
    | succ n => exact MeasurableSet.disjointed (fun n => hD (g n)) n
  have hDA (n : ℕ) : A (n+1)⊆U := (disjointed_le V n).trans (subset_iUnion V n)
  have hDd : Pairwise (onFun Disjoint A) := by
    intro a b hab
    cases a <;> cases b
    · contradiction
    · exact disjoint_left.mpr (fun x hx h => hx (hDA _ h))
    · exact disjoint_left.mpr (fun x hx h => h (hDA _ hx))
    · exact disjoint_disjointed V (fun h => hab (congrArg Nat.succ h))
  have hCovered : (⋃ n,A (n+1))=U := iUnion_disjointed
  have hAU : (⋃ i,A i)=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x∈U
    · have h' : x∈⋃ n,A (n+1) := by rwa [hCovered]
      obtain ⟨n,hn⟩ := mem_iUnion.mp h'
      exact mem_iUnion.mpr ⟨n+1,hn⟩
    · exact mem_iUnion.mpr ⟨0,h⟩
  let E : ℕ→TraceLiftIndex P p
    | 0 => e₀
    | n+1 => g n
  obtain ⟨e,he⟩ := tracePasting_partition_cuts hp hP hFull ⟨A,hAm,hDd,hAU⟩ E e₀
  have hLocal (n : ℕ) :
      ((P e.1).restrict C).map p ≥ μ.restrict (A (n+1)) := by
    have eC : C =ᵐ[P (g n).1] p ⁻¹' D (g n) := hE _
    have hle : p ⁻¹' A (n+1) ⊆ p ⁻¹' D (g n) := preimage_mono (disjointed_le V n)
    have hR : ((P (g n).1).restrict C).restrict (p ⁻¹' A (n+1)) =
        (P (g n).1).restrict (p ⁻¹' A (n+1)) := by
      rw [Measure.restrict_congr_set eC,Measure.restrict_restrict_of_subset hle]
    have hEq : ((P e.1).restrict C).restrict (p ⁻¹' A (n+1)) =
        (P e.1).restrict (p ⁻¹' A (n+1)) := by
      rw [Measure.restrict_comm (hp (hAm (n+1))),he (n+1)]
      change ((P (g n).1).restrict (p ⁻¹' A (n+1))).restrict C=_
      rw [Measure.restrict_comm hC,hR]
    calc
      μ.restrict (A (n+1)) = ((P e.1).restrict (p ⁻¹' A (n+1))).map p := by
        rw [← Measure.restrict_map hp (hAm (n+1)),hP]
      _ = (((P e.1).restrict C).restrict (p ⁻¹' A (n+1))).map p :=
        congrArg (fun r : Measure S => r.map p) hEq.symm
      _ ≤ ((P e.1).restrict C).map p := Measure.map_mono Measure.restrict_le_self hp
  have hFullMap : ((P e.1).restrict C).map p = μ.restrict U := by
    apply le_antisymm ((hMap e).trans_le (hu e))
    let m0 := ((P e.1).restrict C).map p
    have hf (n : ℕ) : μ.restrict (A (n+1))≤m0.restrict (A (n+1)) := by
      have h := Measure.restrict_mono_measure (hLocal n) (A (n+1))
      rwa [Measure.restrict_restrict_of_subset le_rfl] at h
    have hD' : Pairwise (onFun Disjoint (fun n : ℕ => A (n+1))) :=
      fun a b h => hDd (by omega : a+1≠b+1)
    rw [← hCovered,Measure.restrict_iUnion hD' (fun n => hAm (n+1))]
    calc
      _ ≤ Measure.sum (fun n => m0.restrict (A (n+1))) := by
        apply Measure.le_iff.mpr
        intro B hB
        rw [Measure.sum_apply _ hB,Measure.sum_apply _ hB]
        exact ENNReal.tsum_le_tsum (fun n => hf n B)
      _ ≤ m0 := by
        rw [← Measure.restrict_iUnion hD' (fun n => hAm (n+1))]
        exact Measure.restrict_le_self
  have hZ : ((P e.1).restrict C) Cᶜ=0 := by
    rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty]
  exact ⟨U,⟨hU,fun j => (hMap j).trans_le (hu j),
    ⟨(P e.1).restrict C,⟨(CountablyGeneratedAC.generator _ e).mono Measure.restrict_le_self,
      hFullMap⟩,hZ⟩⟩,e,hFullMap⟩

#print axioms tracePasting_partition_cuts
#print axioms traceAvailability_extreme_attains
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem EventTrace.measure_restrict {ρ : Measure S} (h : EventTrace p ρ)
    (C : Set S) : EventTrace p (ρ.restrict C) := by
  intro B hB
  obtain ⟨D,hD,hEq⟩ := h B hB
  exact ⟨D,hD,Measure.restrict_le_self.absolutelyContinuous.ae_eq hEq⟩

include hp in
theorem eventTrace_glue_complementary_base_cuts (ρ : Measure S) {A : Set X}
    (hA : MeasurableSet A) (h₁ : EventTrace p (ρ.restrict (p ⁻¹' A)))
    (h₂ : EventTrace p (ρ.restrict (p ⁻¹' Aᶜ))) : EventTrace p ρ := by
  intro C hC
  obtain ⟨U,hU,hE₁⟩ := h₁ C hC
  obtain ⟨V,hV,hE₂⟩ := h₂ C hC
  let D := (U∩A)∪(V∩Aᶜ)
  refine ⟨D,(hU.inter hA).union (hV.inter hA.compl),?_⟩
  apply ae_of_ae_restrict_of_ae_restrict_compl (p ⁻¹' A)
  · filter_upwards [hE₁,ae_restrict_mem (μ := ρ) (hp hA)] with x h hx
    change (x∈C)=(p x∈D)
    have hx' : p x∈A := hx
    simpa [D,hx'] using h
  · rw [← preimage_compl]
    filter_upwards [hE₂,ae_restrict_mem (μ := ρ) (hp hA.compl)] with x h hx
    change (x∈C)=(p x∈D)
    have hx' : p x∉A := hx
    simpa [D,hx'] using h

def baseCutLifts (P : Y→Measure S) (p : S→X) (A : Set X) (i : Y) : Measure S :=
  (P i).restrict (p ⁻¹' A)

instance baseCutLifts_finite (A : Set X) (i : Y) :
    IsFiniteMeasure (baseCutLifts P p A i) :=
  isFiniteMeasure_of_le _ Measure.restrict_le_self

include hp hP in
theorem baseCutLifts_map {A : Set X} (hA : MeasurableSet A) (i : Y) :
    (baseCutLifts P p A i).map p=μ.restrict A := by
  rw [baseCutLifts,← Measure.restrict_map hp hA,hP]

include hp hP hFull in
theorem baseCutLifts_complete {A : Set X} (hA : MeasurableSet A) (e₀ : Y) :
    GeneratedCompleteLiftFamily (baseCutLifts P p A) p (μ.restrict A) := by
  intro ρ _ hρ hM
  let v := ρ+baseCutLifts P p Aᶜ e₀
  have hv : v.map p=μ := by
    rw [show v=ρ+baseCutLifts P p Aᶜ e₀ from rfl,Measure.map_add _ _ hp,hM,
      baseCutLifts_map hp hP hA.compl,Measure.restrict_add_restrict_compl hA]
  letI : IsFiniteMeasure v := measure_solidHull_finite hp hv.le
  have hρ' := hρ.of_generators (fun i =>
    (CountablyGeneratedAC.generator P i).mono Measure.restrict_le_self)
  have hVac : CountablyGeneratedAC P v := hρ'.add
    ((CountablyGeneratedAC.generator P e₀).mono Measure.restrict_le_self)
  obtain ⟨i,hi⟩ := hFull v hVac hv
  have hRs : ρ.restrict (p ⁻¹' A)=ρ := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    change ρ ((p ⁻¹' A)ᶜ)=0
    rw [← preimage_compl,← Measure.map_apply hp hA.compl,hM,
      Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]
  refine ⟨i,?_⟩
  rw [baseCutLifts,hi,show v=ρ+(P e₀).restrict (p ⁻¹' Aᶜ) from rfl,
    Measure.restrict_add,hRs,Measure.restrict_restrict (hp hA),preimage_compl,
    inter_compl_self,Measure.restrict_empty,add_zero]

include hp hP hFull in
theorem baseCutLifts_paste {A : Set X} (hA : MeasurableSet A) (i j : Y) :
    ∃ k, baseCutLifts P p A k=baseCutLifts P p A i ∧
      baseCutLifts P p Aᶜ k=baseCutLifts P p Aᶜ j := by
  let v := baseCutLifts P p A i+baseCutLifts P p Aᶜ j
  have hv : v.map p=μ := by
    rw [show v=baseCutLifts P p A i+baseCutLifts P p Aᶜ j from rfl,
      Measure.map_add _ _ hp,baseCutLifts_map hp hP hA,baseCutLifts_map hp hP hA.compl,
      Measure.restrict_add_restrict_compl hA]
  letI : IsFiniteMeasure v := measure_solidHull_finite hp hv.le
  obtain ⟨k,hk⟩ := hFull v
    (((CountablyGeneratedAC.generator P i).mono Measure.restrict_le_self).add
      ((CountablyGeneratedAC.generator P j).mono Measure.restrict_le_self)) hv
  refine ⟨k,?_,?_⟩
  · rw [baseCutLifts,baseCutLifts,hk,show v=baseCutLifts P p A i+baseCutLifts P p Aᶜ j from rfl,
      Measure.restrict_add,baseCutLifts,baseCutLifts,Measure.restrict_restrict_of_subset le_rfl,
      Measure.restrict_restrict (hp hA),preimage_compl,inter_compl_self,Measure.restrict_empty,add_zero]
  · rw [baseCutLifts,baseCutLifts,hk,show v=baseCutLifts P p A i+baseCutLifts P p Aᶜ j from rfl,
      Measure.restrict_add,baseCutLifts,baseCutLifts,Measure.restrict_restrict_of_subset le_rfl,
      Measure.restrict_restrict (hp hA.compl),preimage_compl,compl_inter_self,Measure.restrict_empty,zero_add]

include hp hP hFull in
theorem baseCutTrace_extends {A : Set X} (hA : MeasurableSet A)
    (e₀ : TraceLiftIndex P p) (j : TraceLiftIndex (baseCutLifts P p A) p) :
    ∃ e : TraceLiftIndex P p, baseCutLifts P p A e.1=baseCutLifts P p A j.1 := by
  obtain ⟨k,hk,hk'⟩ := baseCutLifts_paste hp hP hFull hA j.1 e₀.1
  have hD₁ : EventTrace p ((P k).restrict (p ⁻¹' A)) := by
    change EventTrace p (baseCutLifts P p A k)
    rw [hk]
    exact j.2
  have hD₂ : EventTrace p ((P k).restrict (p ⁻¹' Aᶜ)) :=
    by
      change EventTrace p (baseCutLifts P p Aᶜ k)
      rw [hk']
      exact EventTrace.measure_restrict e₀.2 _
  exact ⟨⟨k,eventTrace_glue_complementary_base_cuts hp (P k) hA hD₁ hD₂⟩,hk⟩

#print axioms eventTrace_glue_complementary_base_cuts
#print axioms baseCutLifts_complete
#print axioms baseCutTrace_extends
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

structure ActualBaseAtoms (μ : Measure X) where
  atom : ℕ→Set X
  measurable : ∀ n, MeasurableSet (atom n)
  disjoint : Pairwise (onFun Disjoint atom)
  empty_or_atom : ∀ n, atom n=∅ ∨ PositiveMeasureAtom μ (atom n)
  residual_diffuse : EventAtomlessOn μ (⋃ n, atom n)ᶜ

theorem actualBaseAtoms_exists (μ : Measure X) [IsFiniteMeasure μ] : Nonempty (ActualBaseAtoms μ) := by
  obtain ⟨A,_,hM,hD,hAt,hDiff⟩ := atomless_remaining_after_atoms μ
    (MeasurableSet.univ : MeasurableSet (univ : Set X))
  exact ⟨⟨A,hM,hD,hAt,by simpa only [Set.sdiff_eq,univ_inter] using hDiff⟩⟩

def ActualBaseAtoms.region (B : ActualBaseAtoms μ) : Set X := ⋃ n,B.atom n

theorem ActualBaseAtoms.region_measurable (B : ActualBaseAtoms μ) : MeasurableSet B.region :=
  MeasurableSet.iUnion B.measurable

def AtomicDeterministic (B : ActualBaseAtoms μ) (p : S→X) (ρ : Measure S) : Prop :=
  ∀ n (C : Set S), MeasurableSet C →
    ρ (C∩p ⁻¹' B.atom n)=0 ∨ ρ (C∩p ⁻¹' B.atom n)=μ (B.atom n)

theorem ActualBaseAtoms.zero_or_full_inter (B : ActualBaseAtoms μ)
    (n : ℕ) {D : Set X} (hD : MeasurableSet D) :
    μ (D∩B.atom n)=0 ∨ μ (D∩B.atom n)=μ (B.atom n) := by
  obtain h | h := B.empty_or_atom n
  · left
    rw [h,inter_empty,measure_empty]
  by_cases he : μ (D∩B.atom n)=0
  · exact Or.inl he
  right
  unfold PositiveMeasureAtom at h
  have hz := h.2.2 (D∩B.atom n) inter_subset_right (hD.inter (B.measurable n))
    (pos_iff_ne_zero.mpr he)
  have h' := measure_sdiff_add_inter (μ := μ) (B.atom n) (hD.inter (B.measurable n))
  rwa [hz,zero_add,inter_eq_right.mpr inter_subset_right] at h'

include hp hP in
theorem traceLift_atomicDeterministic (B : ActualBaseAtoms μ) (e : TraceLiftIndex P p) :
    AtomicDeterministic B p (P e.1) := by
  intro n C hC
  obtain ⟨D,hD,hE⟩ := e.2 C hC
  have hEq : C∩p ⁻¹' B.atom n =ᵐ[P e.1] p ⁻¹' (D∩B.atom n) :=
    hE.mono fun s hs => by change (s∈C)=(p s∈D) at hs; simp only [mem_inter_iff,mem_preimage,hs]
  rw [measure_congr hEq,← Measure.map_apply hp (hD.inter (B.measurable n)),hP]
  exact B.zero_or_full_inter n hD

include hp hP in
theorem atomicDeterministic_restriction_trace (B : ActualBaseAtoms μ) (i : Y)
    (hi : AtomicDeterministic B p (P i)) :
    EventTrace p (baseCutLifts P p B.region i) := by
  classical
  intro C hC
  let full (n : ℕ) := P i (C∩p ⁻¹' B.atom n)=μ (B.atom n)
  let D := ⋃ n, if full n then B.atom n else ∅
  have hDm : MeasurableSet D :=
    MeasurableSet.iUnion (fun n => by by_cases h : full n <;> simp [h,B.measurable])
  have hTotal (n : ℕ) : P i (p ⁻¹' B.atom n)=μ (B.atom n) := by
    rw [← Measure.map_apply hp (B.measurable n),hP]
  have hLocal (n : ℕ) : C =ᵐ[(P i).restrict (p ⁻¹' B.atom n)] p ⁻¹' D := by
    by_cases hf : full n
    · have hz : (P i).restrict (p ⁻¹' B.atom n) Cᶜ=0 := by
        rw [Measure.restrict_apply hC.compl,inter_comm,← Set.sdiff_eq]
        have he := measure_sdiff_add_inter (μ := P i) (p ⁻¹' B.atom n) hC
        rw [inter_comm (p ⁻¹' B.atom n) C,show P i (C∩p ⁻¹' B.atom n)=μ (B.atom n) from hf,hTotal] at he
        apply (ENNReal.add_right_inj (measure_ne_top μ (B.atom n))).mp
        rw [add_comm (μ (B.atom n)),he,add_zero]
      filter_upwards [ae_iff.mpr hz,ae_restrict_mem (μ := P i) (hp (B.measurable n))] with x hx hxa
      have hx' : x∈C := hx
      have hd : p x∈D := mem_iUnion.mpr ⟨n,by simpa [hf] using hxa⟩
      change (x∈C)=(p x∈D)
      simp [hx',hd]
    · have hz : (P i).restrict (p ⁻¹' B.atom n) C=0 := by
        rw [Measure.restrict_apply hC]
        exact (hi n C hC).resolve_right hf
      have hNC : ∀ᵐ x ∂(P i).restrict (p ⁻¹' B.atom n), x∉C := ae_iff.mpr (by simpa using hz)
      filter_upwards [hNC,ae_restrict_mem (μ := P i) (hp (B.measurable n))] with x hx hxa
      have hd : p x∉D := by
        intro h
        obtain ⟨k,hk⟩ := mem_iUnion.mp h
        by_cases hk' : full k
        · have hxk : p x∈B.atom k := by simpa [hk'] using hk
          have e : k=n := by
            by_contra h
            exact (disjoint_left.mp (B.disjoint h)) hxk hxa
          exact hf (e ▸ hk')
        · simp [hk'] at hk
      change (x∈C)=(p x∈D)
      have hx' : x∉C := hx
      simp [hx',hd]
  have hD : Pairwise (onFun Disjoint (fun n => p ⁻¹' B.atom n)) :=
    fun a b hab => (B.disjoint hab).preimage p
  refine ⟨D,hDm,?_⟩
  rw [baseCutLifts,ActualBaseAtoms.region,preimage_iUnion,Measure.restrict_iUnion hD (fun n => hp (B.measurable n))]
  apply ae_eq_set.mpr
  constructor
  · rw [Measure.sum_apply _ (hC.diff (hp hDm))]
    exact ENNReal.tsum_eq_zero.mpr (fun n => (ae_eq_set.mp (hLocal n)).1)
  · rw [Measure.sum_apply _ ((hp hDm).diff hC)]
    exact ENNReal.tsum_eq_zero.mpr (fun n => (ae_eq_set.mp (hLocal n)).2)

include hp hP hFull in
theorem atomicDeterministic_actual_trace_extension (B : ActualBaseAtoms μ) (i : Y)
    (hi : AtomicDeterministic B p (P i)) (e₀ : TraceLiftIndex P p) :
    ∃ e : TraceLiftIndex P p, baseCutLifts P p B.region e.1=baseCutLifts P p B.region i :=
  baseCutTrace_extends hp hP hFull B.region_measurable e₀
    ⟨i,atomicDeterministic_restriction_trace hp hP B i hi⟩

def originalSetwiseTrace (P : Y→Measure S) (p : S→X) :
    Set (OriginalMeasureEvent S→ℝ) :=
  range (fun e : TraceLiftIndex P p => originalSetwiseRead (P e.1))

include hp hP hFull in
theorem originalSetwiseTrace_necessary (B : ActualBaseAtoms μ)
    (e₀ : TraceLiftIndex P p) (i : Y)
    (hi : originalSetwiseRead (P i)∈closure (originalSetwiseTrace P p)) :
    TraceNullLaw P p (P i) ∧ AtomicDeterministic B p (P i) := by
  have hSub : originalSetwiseTrace P p⊆originalSetwiseConvTrace P p := by
    rintro x ⟨e,rfl⟩
    exact ⟨signedPhysicalRow P e.1,subset_convexHull ℝ _ ⟨e,rfl⟩,originalSignedRead_physical e.1⟩
  refine ⟨(originalSetwiseConvTrace_net_iff hp hP hFull e₀ i).mp (closure_mono hSub hi),?_⟩
  intro n C hC
  let D : OriginalMeasureEvent S := ⟨C∩p ⁻¹' B.atom n,hC.inter (hp (B.measurable n))⟩
  let K : Set (OriginalMeasureEvent S→ℝ) :=
    {x | x D=0} ∪ {x | x D=μ.real (B.atom n)}
  have hK : IsClosed K := (isClosed_eq (continuous_apply _) continuous_const).union
    (isClosed_eq (continuous_apply _) continuous_const)
  have hT : originalSetwiseTrace P p⊆K := by
    rintro x ⟨e,rfl⟩
    have he := traceLift_atomicDeterministic hp hP B e n C hC
    exact he.imp (fun h => by change (P e.1 (C∩p ⁻¹' B.atom n)).toReal=0; rw [h,ENNReal.toReal_zero])
      (fun h => congrArg ENNReal.toReal h)
  obtain h | h := (closure_minimal hT hK) hi
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)
  · exact Or.inr ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h)

#print axioms actualBaseAtoms_exists
#print axioms atomicDeterministic_actual_trace_extension
#print axioms originalSetwiseTrace_necessary
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 680000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem traceNullLaw_baseCut_iff {A : Set X} (hA : MeasurableSet A) (e₀ : TraceLiftIndex P p)
    (i : Y) :
    TraceNullLaw (baseCutLifts P p A) p (baseCutLifts P p A i) ↔
      TraceNullLaw P p (baseCutLifts P p A i) := by
  constructor
  · intro h C hC
    apply h C
    refine ⟨hC.1,fun e => ?_⟩
    obtain ⟨v,hv⟩ := baseCutTrace_extends hp hP hFull hA e₀ e
    rw [← hv,baseCutLifts,Measure.restrict_apply hC.1]
    exact measure_mono_null inter_subset_left (hC.2 v)
  · intro h C hC
    have hz : TraceNullEvent P p (C∩p ⁻¹' A) := by
      refine ⟨hC.1.inter (hp hA),fun e => ?_⟩
      simpa only [baseCutLifts,Measure.restrict_apply hC.1] using
        hC.2 ⟨e.1,EventTrace.measure_restrict e.2 _⟩
    have hf : baseCutLifts P p A i (C∩p ⁻¹' A)=0 := h _ hz
    simpa only [baseCutLifts,Measure.restrict_apply hC.1,
      Measure.restrict_apply (hC.1.inter (hp hA)),inter_assoc,inter_self] using hf

include hp hP hFull in
theorem traceFragmentDensityChart_baseCut {A : Set X} (hA : MeasurableSet A)
    (e₀ : TraceLiftIndex P p) (i : Y) (F : TraceFragmentDensityChart P p (P i)) :
    ∃ K : TraceFragmentDensityChart (baseCutLifts P p A) p (baseCutLifts P p A i),
      K.mass=F.mass := by
  let E := p ⁻¹' A
  let G := traceLift P p
  let L := traceLift (baseCutLifts P p A) p
  have hE : MeasurableSet E := hp hA
  have hc (e : TraceLiftIndex P p) : CountablyGeneratedAC L ((G e).restrict E) :=
    CountablyGeneratedAC.generator L ⟨e.1,EventTrace.measure_restrict e.2 E⟩
  have hLoc :
      finiteBandPart L (baseCutLifts P p A i)=(finiteBandPart G (P i)).restrict E := by
    refine finiteBandPart_eq_of_split L (b := (finiteBandRest G (P i)).restrict E) ?_ ?_ ?_
    · rw [← Measure.restrict_add,finiteBandPart_add_rest]
      rfl
    · exact ((finiteBandPart_mem G (P i)).restrict_family hE).of_generators hc
    · intro j
      obtain ⟨e,he⟩ := baseCutTrace_extends hp hP hFull hA e₀ j
      change (finiteBandRest G (P i)).restrict E ⟂ₘ baseCutLifts P p A j.1
      rw [← he]
      exact (finiteBandRest_singular G (P i) e).mono Measure.restrict_le_self Measure.restrict_le_self
  let J : TraceFragmentDecomposition (baseCutLifts P p A) p (baseCutLifts P p A i) := {
    source := fun q => ⟨(F.fragments.source q).1,EventTrace.measure_restrict (F.fragments.source q).2 E⟩
    carrier := F.fragments.carrier
    measurable_carrier := F.fragments.measurable_carrier
    disjoint := F.fragments.disjoint
    source_ac := fun q => by
      change ((P i).restrict E).restrict (F.fragments.carrier q)≪(P (F.fragments.source q).1).restrict E
      rw [Measure.restrict_comm (F.fragments.measurable_carrier q)]
      exact (F.fragments.source_ac q).restrict E
    exact_projection := by
      rw [show finiteBandPart (traceLift (baseCutLifts P p A) p) (baseCutLifts P p A i)=_ from hLoc,
        ← F.fragments.exact_projection,Measure.restrict_sum _ hE]
      apply congrArg Measure.sum
      funext q
      change ((P i).restrict E).restrict (F.fragments.carrier q)=_
      exact Measure.restrict_comm (F.fragments.measurable_carrier q) }
  refine ⟨⟨J,F.mass,F.measurable_mass,F.sum_le_one,fun q => ?_⟩,rfl⟩
  change ((P (F.fragments.source q).1).restrict E).withDensity (F.mass q∘p)=
    ((P i).restrict E).restrict (F.fragments.carrier q)
  rw [← restrict_withDensity hE,F.actual_mass,Measure.restrict_comm (F.fragments.measurable_carrier q)]

#print axioms traceNullLaw_baseCut_iff
#print axioms traceFragmentDensityChart_baseCut
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 680000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem EventAtomlessOn.restrict_is_atomless {A : Set X} (hA : MeasurableSet A)
    (h : EventAtomlessOn μ A) : EventAtomlessOn (μ.restrict A) univ := by
  intro C _ hC hpos
  have hp : 0<μ (C∩A) := by rwa [Measure.restrict_apply hC] at hpos
  obtain ⟨E,hE,hEm,hEp,hEc⟩ := h (C∩A) inter_subset_right (hC.inter hA) hp
  have hEA : E⊆A := hE.trans inter_subset_right
  refine ⟨E,hE.trans inter_subset_left,hEm,?_ ,?_⟩
  · rwa [Measure.restrict_apply hEm,inter_eq_left.mpr hEA]
  · rw [Measure.restrict_apply (hC.diff hEm)]
    have hs : (C\E)∩A=(C∩A)\E := by ext x; simp only [mem_inter_iff,Set.mem_sdiff]; tauto
    exact hs.symm ▸ hEc

/-- Finite Hall selection for scalar masses on a genuinely atomless,
arbitrary measure algebra. Finite support patterns determine all splits. -/
theorem EventAtomlessOn.finiteMassAssignment {I : Type*} [Fintype I] [Nonempty I]
    (hAtomless : EventAtomlessOn μ (univ : Set X))
    (D : I→Set X) (hD : ∀ i, MeasurableSet (D i)) (γ : I→Measure X)
    (hγ : Measure.sum γ=μ) (hSub : ∀ i, γ i≤μ.restrict (D i)) :
    ∃ A : MeasureCellPartition (univ : Set X) I,
      ∀ i, μ (A.cells i)=γ i univ ∧ μ (A.cells i\D i)=0 := by
  classical
  let C := finiteOriginalTestPartition D hD
  have hsum (b : I→Bool) : (∑ i, γ i (C.cells b))=μ (C.cells b) := by
    rw [← hγ,Measure.sum_apply _ (C.measurable b),tsum_fintype]
  choose T hT using fun b => (hAtomless.mono (subset_univ (C.cells b))).indexed_partition
    (C.measurable b) I (fun i => γ i (C.cells b)) (hsum b)
  let A (i : I) := ⋃ b, (T b).cells i
  have ham (i : I) : MeasurableSet (A i) := MeasurableSet.iUnion (fun b => (T b).measurable i)
  have hd (i : I) : Pairwise (onFun Disjoint (fun b => (T b).cells i)) :=
    fun b c hbc => (C.disjoint hbc).mono ((T b).sub i) ((T c).sub i)
  refine ⟨⟨A,ham,?_ ,?_⟩,fun i => ⟨?_,?_⟩⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    obtain ⟨c,hc⟩ := mem_iUnion.mp hy
    by_cases h : b=c
    · subst c
      exact (disjoint_left.mp ((T b).disjoint hij)) hb hc
    · exact (disjoint_left.mp (C.disjoint h)) ((T b).sub _ hb) ((T c).sub _ hc)
  · rw [show (⋃ i,A i)=⋃ b, C.cells b by
      ext x
      simp only [A,mem_iUnion]
      constructor
      · rintro ⟨i,b,h⟩
        exact ⟨b,(T b).sub i h⟩
      · rintro ⟨b,hb⟩
        have hb' : x∈⋃ i,(T b).cells i := (T b).cover.symm ▸ hb
        obtain ⟨i,hi⟩ := mem_iUnion.mp hb'
        exact ⟨i,b,hi⟩,C.cover]
  · change μ (⋃ b,(T b).cells i)=γ i univ
    calc
      μ (⋃ b,(T b).cells i) = ∑' b, μ ((T b).cells i) :=
        measure_iUnion (hd i) (fun b => (T b).measurable i)
      _ = ∑' b, γ i (C.cells b) := tsum_congr (fun b => hT b i)
      _ = γ i (⋃ b,C.cells b) := (measure_iUnion C.disjoint C.measurable).symm
      _ = γ i univ := congrArg (γ i) C.cover
  · have hz (b : I→Bool) : μ ((T b).cells i\D i)=0 := by
      by_cases h : b i=true
      · have hSub' : C.cells b⊆D i := fun x hx => by
          have hx' := mem_iInter.mp hx i
          simpa [h] using hx'
        rw [sdiff_eq_empty.mpr (((T b).sub i).trans hSub'),measure_empty]
      · have hSub' : C.cells b⊆(D i)ᶜ := fun x hx => by
          have hx' := mem_iInter.mp hx i
          simpa [h] using hx'
        have hb : γ i (C.cells b)=0 := by
          have h' := hSub i (D i)ᶜ
          rw [Measure.restrict_apply (hD i).compl,compl_inter_self,measure_empty] at h'
          exact measure_mono_null hSub' (nonpos_iff_eq_zero.mp h')
        exact measure_mono_null sdiff_subset ((hT b i).trans hb)
    change μ ((⋃ b,(T b).cells i)\D i)=0
    rw [iUnion_sdiff]
    exact measure_iUnion_null hz

include hp hP hFull in
theorem atomless_traceNullLaw_match_finite_partition {I : Type*} [Fintype I] [Nonempty I]
    (hDiff : EventAtomlessOn μ (univ : Set X)) (e₀ : TraceLiftIndex P p)
    (i : Y) (hi : TraceNullLaw P p (P i)) (C : MeasureCellPartition (univ : Set S) I) :
    ∃ e : TraceLiftIndex P p, ∀ a, P e.1 (C.cells a)=P i (C.cells a) := by
  classical
  choose D hD e he using fun a =>
    traceAvailability_extreme_attains hp hP hFull e₀ (C.measurable a)
  let γ (a : I) := ((P i).restrict (C.cells a)).map p
  have hγ : Measure.sum γ=μ := by
    rw [show Measure.sum γ=Measure.sum (fun a => ((P i).restrict (C.cells a)).map p) from rfl,
      ← Measure.map_sum hp.aemeasurable,← Measure.restrict_iUnion C.disjoint C.measurable,C.cover,
      Measure.restrict_univ,hP]
  have hsub (a : I) : γ a≤μ.restrict (D a) := by
    have hz := hi _ (traceAvailability_complement_is_null hp (C.measurable a) (hD a))
    have hZ : (γ a) (D a)ᶜ=0 := by
      rw [show γ a=((P i).restrict (C.cells a)).map p from rfl,
        Measure.map_apply hp (hD a).measurable.compl,Measure.restrict_apply (hp (hD a).measurable.compl),
        preimage_compl,inter_comm,← Set.sdiff_eq]
      exact hz
    have hR := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hZ)
    rw [← hR]
    exact Measure.restrict_mono_measure ((Measure.map_mono Measure.restrict_le_self hp).trans_eq (hP i)) _
  obtain ⟨A,hA⟩ := hDiff.finiteMassAssignment D (fun a => (hD a).measurable) γ hγ hsub
  obtain ⟨w,hw⟩ := tracePasting_partition_cuts hp hP hFull A e e₀
  let L (a : I) := (P w.1).restrict (p ⁻¹' A.cells a)
  have hMass (a : I) : L a (C.cells a)=μ (A.cells a) := by
    change ((P w.1).restrict (p ⁻¹' A.cells a)) (C.cells a)=_
    rw [hw,Measure.restrict_apply (C.measurable a),inter_comm,
      ← Measure.restrict_apply (hp (A.measurable a)),← Measure.map_apply hp (A.measurable a),
      he,Measure.restrict_apply (A.measurable a),← measure_sdiff_add_inter (A.cells a) (hD a).measurable,
      (hA a).2,zero_add]
  have hTotal (a : I) : L a univ=μ (A.cells a) := by
    rw [show L a=(P w.1).restrict (p ⁻¹' A.cells a) from rfl,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,← Measure.map_apply hp (A.measurable a),hP]
  have hZ (a : I) : L a (C.cells a)ᶜ=0 := by
    have hs := measure_sdiff_add_inter (μ := L a) univ (C.measurable a)
    rw [Set.sdiff_eq,univ_inter,univ_inter,hMass,hTotal] at hs
    apply (ENNReal.add_right_inj (measure_ne_top μ (A.cells a))).mp
    rw [add_comm (μ (A.cells a)),hs,add_zero]
  have hL : Measure.sum L=P w.1 := by
    rw [show Measure.sum L=Measure.sum (fun a => (P w.1).restrict (p ⁻¹' A.cells a)) from rfl,
      ← Measure.restrict_iUnion (fun a b hab => (A.disjoint hab).preimage p)
        (fun a => hp (A.measurable a)),
      ← preimage_iUnion,A.cover,preimage_univ,Measure.restrict_univ]
  refine ⟨w,fun a => ?_⟩
  rw [← hL,Measure.sum_apply _ (C.measurable a),tsum_eq_single a]
  · rw [hMass,(hA a).1]
    exact by rw [show γ a=((P i).restrict (C.cells a)).map p from rfl,
      Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  · intro b hab
    exact measure_mono_null (fun x hx hx' =>
      disjoint_left.mp (C.disjoint (Ne.symm hab)) hx hx') (hZ b)

#print axioms EventAtomlessOn.finiteMassAssignment
#print axioms atomless_traceNullLaw_match_finite_partition
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 680000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem originalSetwiseTrace_net_iff (B : ActualBaseAtoms μ)
    (e₀ : TraceLiftIndex P p) (i : Y) :
    originalSetwiseRead (P i)∈closure (originalSetwiseTrace P p) ↔
      TraceNullLaw P p (P i) ∧ AtomicDeterministic B p (P i) := by
  refine ⟨originalSetwiseTrace_necessary hp hP hFull B e₀ i,?_⟩
  rintro ⟨hi,ha⟩
  classical
  let A := B.region
  have hA : MeasurableSet A := B.region_measurable
  let Q := baseCutLifts P p Aᶜ
  let ν := μ.restrict Aᶜ
  have hQ : ∀ j, (Q j).map p=ν := baseCutLifts_map hp hP hA.compl
  have hQF : GeneratedCompleteLiftFamily Q p ν := baseCutLifts_complete hp hP hFull hA.compl e₀.1
  let e₁ : TraceLiftIndex Q p := ⟨e₀.1,EventTrace.measure_restrict e₀.2 _⟩
  have hN : TraceNullLaw Q p (Q i) :=
    (traceNullLaw_baseCut_iff hp hP hFull hA.compl e₀ i).mpr
      (fun C hC => le_antisymm ((show Q i≤P i from Measure.restrict_le_self) C |>.trans_eq (hi C hC)) bot_le)
  have hDiff : EventAtomlessOn ν univ :=
    EventAtomlessOn.restrict_is_atomless hA.compl B.residual_diffuse
  apply originalSetwise_finite_agreement_closure
  intro I
  let C : I→Set S := fun j => j.1.1
  have hC (j : I) : MeasurableSet (C j) := j.1.2
  let D := finiteOriginalTestPartition C hC
  letI : Nonempty (I→Bool) := ⟨fun _ => false⟩
  obtain ⟨j,hj⟩ := atomless_traceNullLaw_match_finite_partition hp hQ hQF hDiff e₁ i hN D
  obtain ⟨k,hk,hk'⟩ := baseCutLifts_paste hp hP hFull hA i j.1
  have hkA : EventTrace p ((P k).restrict (p ⁻¹' A)) := by
    change EventTrace p (baseCutLifts P p A k)
    rw [hk]
    exact atomicDeterministic_restriction_trace hp hP B i ha
  have hkAc : EventTrace p ((P k).restrict (p ⁻¹' Aᶜ)) := by
    change EventTrace p (baseCutLifts P p Aᶜ k)
    rw [hk']
    exact j.2
  let w : TraceLiftIndex P p := ⟨k,eventTrace_glue_complementary_base_cuts hp (P k) hA hkA hkAc⟩
  have hEq (b : I→Bool) : P k (D.cells b)=P i (D.cells b) := by
    have ht (j : Y) : P j (D.cells b) =
        baseCutLifts P p A j (D.cells b)+baseCutLifts P p Aᶜ j (D.cells b) := by
      have h := congrArg (fun r : Measure S => r (D.cells b))
        (Measure.restrict_add_restrict_compl (μ := P j) (hp hA))
      simpa only [baseCutLifts,preimage_compl,Measure.add_apply] using h.symm
    rw [ht k,hk,hk',hj b,← ht i]
  refine ⟨originalSetwiseRead (P k),⟨w,rfl⟩,fun a ha => ?_⟩
  exact congrArg ENNReal.toReal
    (finiteOriginalTestPartition_recovers C hC (P k) (P i) hEq ⟨a,ha⟩)

include hp hP hFull in
theorem nearest_actual_trace_on_baseCut {A : Set X} (hA : MeasurableSet A)
    (e₀ : TraceLiftIndex P p) (i : Y) (F : TraceFragmentDensityChart P p (P i))
    (H : LargestFiniteWeightHead F.mass 1) :
    ∃ j : TraceLiftIndex (baseCutLifts P p A) p,
      overlapDistance (baseCutLifts P p A i) (baseCutLifts P p A j.1)=
        (∫⁻ x in A, (1-H.mass 0 x) ∂μ).toReal ∧
      ∀ k : TraceLiftIndex (baseCutLifts P p A) p,
        overlapDistance (baseCutLifts P p A i) (baseCutLifts P p A j.1)≤
        overlapDistance (baseCutLifts P p A i) (baseCutLifts P p A k.1) := by
  let Q := baseCutLifts P p A
  let ν := μ.restrict A
  have hQ : ∀ j, (Q j).map p=ν := baseCutLifts_map hp hP hA
  have hQC : GeneratedCompleteLiftFamily Q p ν := baseCutLifts_complete hp hP hFull hA e₀.1
  obtain ⟨K,hK⟩ := traceFragmentDensityChart_baseCut hp hP hFull hA e₀ i F
  let H' : LargestFiniteWeightHead K.mass 1 := hK.symm ▸ H
  have aux {f g : ℕ→X→ℝ≥0∞} (h : f=g) (A : LargestFiniteWeightHead f 1) :
      (h ▸ A : LargestFiniteWeightHead g 1).mass=A.mass := by cases h; rfl
  have hh : H'.mass=H.mass := aux hK.symm H
  obtain ⟨j,hj,hM,hOpt⟩ := nearest_finite_traceMixture_fixed_chart hp hQ hQC i K 0 H'
  have hf (k : Y) := finiteTraceMixture_one_iff (μ:=ν) hp hQ k
  refine ⟨⟨j,(hf j).mp hj⟩,?_,?_⟩
  · have hMass : Q i univ=μ A := by
      have h := congrArg (fun q : Measure X => q univ) (hQ i)
      simpa only [ν,Measure.map_apply hp MeasurableSet.univ,preimage_univ,
        Measure.restrict_apply MeasurableSet.univ,univ_inter] using h
    have hBn (x : X) : H.mass 0 x≤1 := by
      have h := H.exact_cells x (H.select 0 x)
      simp only [Fin.sum_univ_one,ite_true] at h
      rcases h with h | h
      · simp [h]
      · rw [h]
        exact (ENNReal.le_tsum (f := fun j => F.mass j x) (H.select 0 x)).trans (F.sum_le_one x)
    have hBf : (∫⁻ x,H.mass 0 x ∂ν)≠⊤ := by
      apply ne_top_of_le_ne_top (measure_ne_top ν univ)
      simpa using (lintegral_mono (μ := ν) hBn : (∫⁻ x,H.mass 0 x ∂ν)≤∫⁻ _ ,(1 : ℝ≥0∞) ∂ν)
    have hInt : (∫⁻ x in A, (1-H.mass 0 x) ∂μ) =
        μ A-(∫⁻ x,H.mass 0 x ∂ν) := by
      change (∫⁻ x, (1-H.mass 0 x) ∂ν)=_
      rw [lintegral_sub (H.mass_measurable 0) hBf (Eventually.of_forall hBn),lintegral_const,
        one_mul,show ν univ=μ A by simp [ν]]
    change overlapDistance (Q i) (Q j)=(∫⁻ x in A, (1-H.mass 0 x) ∂μ).toReal
    have hM' : (Q i⊓Q j) univ=(∫⁻ x,H.mass 0 x ∂ν) := by
      have h : (fun x => ∑ k : Fin (0+1), H'.mass k x)=(fun x => H.mass 0 x) := by
        funext x
        change (∑ k : Fin 1, H'.mass k x)=H.mass 0 x
        rw [Fin.sum_univ_one,hh]
      rw [hM,h]
    have hLe : (∫⁻ x,H.mass 0 x ∂ν)≤μ A := by
      have h := lintegral_mono (μ := ν) hBn
      simpa [ν] using h
    rw [overlapDistance,hM',hMass,hInt,ENNReal.toReal_sub_of_le hLe (measure_ne_top μ A)]
  · intro k
    have hel := hOpt k.1 ((hf k.1).mpr k.2)
    apply sub_le_sub_left
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top (Q i) univ)
      ((show Q i⊓Q j≤Q i from inf_le_left) univ)) hel

#print axioms originalSetwiseTrace_net_iff
#print axioms nearest_actual_trace_on_baseCut
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 750000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem atomicDeterministic_iff_trace_on_atom_region (B : ActualBaseAtoms μ)
    (e₀ : TraceLiftIndex P p) (i : Y) :
    AtomicDeterministic B p (P i) ↔ EventTrace p (baseCutLifts P p B.region i) := by
  refine ⟨atomicDeterministic_restriction_trace hp hP B i,?_⟩
  intro h C D hD
  obtain ⟨j,hj⟩ := baseCutTrace_extends hp hP hFull B.region_measurable e₀ ⟨i,h⟩
  have hSub : D∩p ⁻¹' B.atom C⊆p ⁻¹' B.region :=
    inter_subset_right.trans (preimage_mono (subset_iUnion B.atom C))
  have hM : MeasurableSet (D∩p ⁻¹' B.atom C) := hD.inter (hp (B.measurable C))
  have hEq (k : Y) : baseCutLifts P p B.region k (D∩p ⁻¹' B.atom C)=P k (D∩p ⁻¹' B.atom C) := by
    rw [baseCutLifts,Measure.restrict_apply hM,inter_eq_left.mpr hSub]
  have hm := congrArg (fun v : Measure S => v (D∩p ⁻¹' B.atom C)) hj
  rw [hEq,hEq] at hm
  rw [← hm]
  exact traceLift_atomicDeterministic hp hP B j C D hD

include hp hP hFull in
theorem traceNullLaw_iff_two_baseCuts {A : Set X} (hA : MeasurableSet A)
    (e₀ : TraceLiftIndex P p) (i : Y) :
    TraceNullLaw P p (P i) ↔
      TraceNullLaw (baseCutLifts P p A) p (baseCutLifts P p A i) ∧
      TraceNullLaw (baseCutLifts P p Aᶜ) p (baseCutLifts P p Aᶜ i) := by
  rw [traceNullLaw_baseCut_iff hp hP hFull hA e₀ i,traceNullLaw_baseCut_iff hp hP hFull hA.compl e₀ i]
  constructor
  · intro hi
    exact ⟨fun C hC => ((show baseCutLifts P p A i≤P i from Measure.restrict_le_self) C).antisymm
      (by rw [hi C hC]; exact bot_le) |>.trans (hi C hC),
      fun C hC => le_antisymm (((show baseCutLifts P p Aᶜ i≤P i from Measure.restrict_le_self) C).trans_eq
        (hi C hC)) bot_le⟩
  · rintro ⟨h,h'⟩ C hC
    have he : baseCutLifts P p A i+baseCutLifts P p Aᶜ i=P i := by
      rw [baseCutLifts,baseCutLifts,preimage_compl,Measure.restrict_add_restrict_compl (hp hA)]
    rw [← he,Measure.add_apply,h C hC,h' C hC,zero_add]

include hp hP hFull in
theorem traceBandLaw_baseCut_iff {A : Set X} (hA : MeasurableSet A)
    (e₀ : TraceLiftIndex P p) (i : Y) :
    CountablyGeneratedAC (traceLift (baseCutLifts P p A) p) (baseCutLifts P p A i) ↔
      CountablyGeneratedAC (traceLift P p) (baseCutLifts P p A i) := by
  constructor
  · intro h
    apply h.of_generators
    intro e
    obtain ⟨w,hw⟩ := baseCutTrace_extends hp hP hFull hA e₀ e
    change CountablyGeneratedAC (traceLift P p) (baseCutLifts P p A e.1)
    rw [← hw]
    exact (CountablyGeneratedAC.generator (traceLift P p) w).mono Measure.restrict_le_self
  · intro h
    have hr := h.restrict_family (hp hA)
    have he : (baseCutLifts P p A i).restrict (p ⁻¹' A)=baseCutLifts P p A i := by
      rw [baseCutLifts,Measure.restrict_restrict_of_subset le_rfl]
    rw [he] at hr
    exact hr.of_generators (fun e => CountablyGeneratedAC.generator
      (traceLift (baseCutLifts P p A) p) ⟨e.1,EventTrace.measure_restrict e.2 _⟩)

include hp hP hFull in
theorem traceBandLaw_iff_two_baseCuts {A : Set X} (hA : MeasurableSet A)
    (e₀ : TraceLiftIndex P p) (i : Y) :
    CountablyGeneratedAC (traceLift P p) (P i) ↔
      CountablyGeneratedAC (traceLift (baseCutLifts P p A) p) (baseCutLifts P p A i) ∧
      CountablyGeneratedAC (traceLift (baseCutLifts P p Aᶜ) p) (baseCutLifts P p Aᶜ i) := by
  rw [traceBandLaw_baseCut_iff hp hP hFull hA e₀ i,traceBandLaw_baseCut_iff hp hP hFull hA.compl e₀ i]
  constructor
  · exact fun h => ⟨h.mono Measure.restrict_le_self,h.mono Measure.restrict_le_self⟩
  · rintro ⟨h,h'⟩
    have he : baseCutLifts P p A i+baseCutLifts P p Aᶜ i=P i := by
      rw [baseCutLifts,baseCutLifts,preimage_compl,Measure.restrict_add_restrict_compl (hp hA)]
    exact he ▸ h.add h'

theorem overlapDistance_baseCut_add (p : S→X) (hp : Measurable p)
    {A : Set X} (hA : MeasurableSet A) (i j : Y) :
    overlapDistance (P i) (P j)=
      overlapDistance (baseCutLifts P p A i) (baseCutLifts P p A j)+
      overlapDistance (baseCutLifts P p Aᶜ i) (baseCutLifts P p Aᶜ j) := by
  simpa only [baseCutLifts,preimage_compl] using overlapDistance_cut_add (P i) (P j) (hp hA)

include hp hP hFull in
theorem nearest_single_trace_setwiseClosure (B : ActualBaseAtoms μ)
    (e₀ : TraceLiftIndex P p) (i : Y) (F : TraceFragmentDensityChart P p (P i))
    (H : LargestFiniteWeightHead F.mass 1) :
    ∃ N, TraceNullEvent (baseCutLifts P p B.regionᶜ) p N ∧
      (∀ C, TraceNullEvent (baseCutLifts P p B.regionᶜ) p C →
         baseCutLifts P p B.regionᶜ i C≤baseCutLifts P p B.regionᶜ i N) ∧
      ∃ k, originalSetwiseRead (P k)∈closure (originalSetwiseTrace P p) ∧
        overlapDistance (P i) (P k)=
          (baseCutLifts P p B.regionᶜ i).real N+(∫⁻ x in B.region, (1-H.mass 0 x) ∂μ).toReal ∧
        ∀ j, originalSetwiseRead (P j)∈closure (originalSetwiseTrace P p) →
          overlapDistance (P i) (P k)≤overlapDistance (P i) (P j) := by
  let A := B.region
  have hA : MeasurableSet A := B.region_measurable
  let R := baseCutLifts P p A
  let Q := baseCutLifts P p Aᶜ
  have hQ := baseCutLifts_map hp hP hA.compl
  let e : TraceLiftIndex Q p := ⟨e₀.1,EventTrace.measure_restrict e₀.2 _⟩
  obtain ⟨N,hN,hMax,c,hc,hcD,hcOpt⟩ := nearest_traceNullLaw hp hQ
    (baseCutLifts_complete hp hP hFull hA.compl e₀.1) e i
  obtain ⟨a,ha,haOpt⟩ := nearest_actual_trace_on_baseCut hp hP hFull hA e₀ i F H
  obtain ⟨k,hk,hk'⟩ := baseCutLifts_paste hp hP hFull hA a.1 c
  have hkR : EventTrace p (R k) := by rw [show R k=R a.1 from hk]; exact a.2
  have hkQ : TraceNullLaw Q p (Q k) := by
    rw [show Q k=Q c from hk']
    exact hc
  have hkW := (traceNullLaw_iff_two_baseCuts hp hP hFull hA e₀ k).mpr
    ⟨traceBand_traceNullLaw _ (CountablyGeneratedAC.generator (traceLift R p) ⟨k,hkR⟩),hkQ⟩
  have hkAt := (atomicDeterministic_iff_trace_on_atom_region hp hP hFull B e₀ k).mpr hkR
  refine ⟨N,hN,fun C hC => (hMax C hC).1,k,
    (originalSetwiseTrace_net_iff hp hP hFull B e₀ k).mpr ⟨hkW,hkAt⟩,?_ ,?_⟩
  · rw [overlapDistance_baseCut_add p hp hA i k,hk,hk',ha,hcD,add_comm]
  · intro j hj
    obtain ⟨hjW,hjAt⟩ := (originalSetwiseTrace_net_iff hp hP hFull B e₀ j).mp hj
    have hjR := (atomicDeterministic_iff_trace_on_atom_region hp hP hFull B e₀ j).mp hjAt
    have hjQ := ((traceNullLaw_iff_two_baseCuts hp hP hFull hA e₀ j).mp hjW).2
    rw [overlapDistance_baseCut_add p hp hA i k,overlapDistance_baseCut_add p hp hA i j,hk,hk']
    exact add_le_add (haOpt ⟨j,hjR⟩) (hcOpt j hjQ)

#print axioms atomicDeterministic_iff_trace_on_atom_region
#print axioms traceBandLaw_iff_two_baseCuts
#print axioms nearest_single_trace_setwiseClosure
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
open MeasureTheory Set Filter Function InvariantsAndUniversality.StatisticalExperiments
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem originalSetwiseTrace_sequence_necessary (B : ActualBaseAtoms μ)
    (e₀ : TraceLiftIndex P p) (i : Y)
    (hi : originalSetwiseRead (P i)∈seqClosure (originalSetwiseTrace P p)) :
    CountablyGeneratedAC (traceLift P p) (P i) ∧ AtomicDeterministic B p (P i) := by
  have hSub : originalSetwiseTrace P p⊆originalSetwiseConvTrace P p := by
    rintro x ⟨e,rfl⟩
    exact ⟨signedPhysicalRow P e.1,subset_convexHull ℝ _ ⟨e,rfl⟩,originalSignedRead_physical e.1⟩
  have ht : originalSetwiseRead (P i)∈seqClosure (originalSetwiseConvTrace P p) := by
    obtain ⟨s,hs,ht⟩ := hi
    exact ⟨s,fun n => hSub (hs n),ht⟩
  exact ⟨(originalSetwiseConvTrace_sequence_iff hp hP hFull e₀ i).mp ht,
    (originalSetwiseTrace_necessary hp hP hFull B e₀ i (seqClosure_subset_closure hi)).2⟩

include hp hP hFull in
theorem nearest_traceBand_on_baseCut {A : Set X} (hA : MeasurableSet A)
    (e₀ : TraceLiftIndex P p) (i : Y) (F : TraceFragmentDensityChart P p (P i)) :
    ∃ j, CountablyGeneratedAC (traceLift (baseCutLifts P p A) p) (baseCutLifts P p A j) ∧
      overlapDistance (baseCutLifts P p A i) (baseCutLifts P p A j)=
        (∫⁻ x in A, (1-∑' q,F.mass q x) ∂μ).toReal ∧
      ∀ k, CountablyGeneratedAC (traceLift (baseCutLifts P p A) p) (baseCutLifts P p A k) →
        overlapDistance (baseCutLifts P p A i) (baseCutLifts P p A j)≤
        overlapDistance (baseCutLifts P p A i) (baseCutLifts P p A k) := by
  let Q := baseCutLifts P p A
  let ν := μ.restrict A
  have hQ : ∀ j, (Q j).map p=ν := baseCutLifts_map hp hP hA
  have hQC : GeneratedCompleteLiftFamily Q p ν := baseCutLifts_complete hp hP hFull hA e₀.1
  let e₁ : TraceLiftIndex Q p := ⟨e₀.1,EventTrace.measure_restrict e₀.2 _⟩
  obtain ⟨K,hK⟩ := traceFragmentDensityChart_baseCut hp hP hFull hA e₀ i F
  obtain ⟨j,hj,hd,hmin⟩ := nearest_traceBandLift hp hQ hQC i e₁
  refine ⟨j,hj,hd.trans ?_,hmin⟩
  have hr := traceResidual_mass_is_integral hp hQ i K
  rw [hK] at hr
  exact congrArg ENNReal.toReal hr

include hp hP hFull in
theorem nearest_original_atomic_traceBand_class (B : ActualBaseAtoms μ)
    (e₀ : TraceLiftIndex P p) (i : Y) (F : TraceFragmentDensityChart P p (P i))
    (H : LargestFiniteWeightHead F.mass 1) :
    ∃ k, CountablyGeneratedAC (traceLift P p) (P k) ∧ AtomicDeterministic B p (P k) ∧
      overlapDistance (P i) (P k)=
        (∫⁻ x in B.regionᶜ, (1-∑' q,F.mass q x) ∂μ).toReal+
        (∫⁻ x in B.region, (1-H.mass 0 x) ∂μ).toReal ∧
      ∀ j, CountablyGeneratedAC (traceLift P p) (P j) → AtomicDeterministic B p (P j) →
        overlapDistance (P i) (P k)≤overlapDistance (P i) (P j) := by
  let A := B.region
  have hA : MeasurableSet A := B.region_measurable
  let R := baseCutLifts P p A
  let Q := baseCutLifts P p Aᶜ
  obtain ⟨c,hc,hcD,hcOpt⟩ := nearest_traceBand_on_baseCut hp hP hFull hA.compl e₀ i F
  obtain ⟨a,ha,haOpt⟩ := nearest_actual_trace_on_baseCut hp hP hFull hA e₀ i F H
  obtain ⟨k,hk,hk'⟩ := baseCutLifts_paste hp hP hFull hA a.1 c
  have hkR : EventTrace p (R k) := by rw [show R k=R a.1 from hk]; exact a.2
  have hkQ : CountablyGeneratedAC (traceLift Q p) (Q k) := by rw [show Q k=Q c from hk']; exact hc
  have hkAC := (traceBandLaw_iff_two_baseCuts hp hP hFull hA e₀ k).mpr
    ⟨CountablyGeneratedAC.generator (traceLift R p) ⟨k,hkR⟩,hkQ⟩
  have hkAt := (atomicDeterministic_iff_trace_on_atom_region hp hP hFull B e₀ k).mpr hkR
  refine ⟨k,hkAC,hkAt,?_ ,?_⟩
  · rw [overlapDistance_baseCut_add p hp hA i k,hk,hk',ha,hcD,add_comm]
  · intro j hjW hjAt
    have hjR := (atomicDeterministic_iff_trace_on_atom_region hp hP hFull B e₀ j).mp hjAt
    have hjQ := ((traceBandLaw_iff_two_baseCuts hp hP hFull hA e₀ j).mp hjW).2
    rw [overlapDistance_baseCut_add p hp hA i k,overlapDistance_baseCut_add p hp hA i j,hk,hk']
    exact add_le_add (haOpt ⟨j,hjR⟩) (hcOpt j hjQ)

#print axioms originalSetwiseTrace_sequence_necessary
#print axioms nearest_traceBand_on_baseCut
#print axioms nearest_original_atomic_traceBand_class
end
end InvariantsAndUniversality.MeasureGeometry
