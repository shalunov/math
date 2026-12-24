module
public import PrintedComparisonCounterexampleGeometry
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsUniversality.Transport.Transfer (fair)

def comparisonUnitLaw : Measure Unit := Measure.dirac ()

instance : IsProbabilityMeasure comparisonUnitLaw := inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))

def comparisonExampleLifts (R : Measure ComparisonStream) :=
  {v : Measure ComparisonStream // IsProbabilityMeasure v ∧ v≪R}

def comparisonExampleRow {R : Measure ComparisonStream} (v : comparisonExampleLifts R) :=
  v.1

instance comparisonExampleRow_isProb {R : Measure ComparisonStream} (v : comparisonExampleLifts R) :
    IsProbabilityMeasure (comparisonExampleRow v) := v.2.1

instance comparisonExampleLifts_nonempty (R : Measure ComparisonStream) [IsProbabilityMeasure R] :
    Nonempty (comparisonExampleLifts R) := ⟨⟨R,inferInstance,.rfl⟩⟩

theorem comparison_example_rows_mark (R : Measure ComparisonStream) (v : comparisonExampleLifts R) :
    (comparisonExampleRow v).map comparisonUnitMark=comparisonUnitLaw := by
  rw [comparison_unit_mark_mass,measure_univ,one_smul]
  rfl

theorem generated_ac_of_ref {X I : Type*} [MeasurableSpace X] {G : I→Measure X}
    {R a : Measure X} (h : ∀ i,G i≪R) (ha : CountablyGeneratedAC G a) : a≪R := by
  obtain ⟨K,hK,hac⟩ := ha
  let _ := hK.to_subtype
  exact hac.trans (Measure.absolutelyContinuous_sum_left (fun i=>h i.1))

theorem comparison_example_generated_iff (R : Measure ComparisonStream) [IsProbabilityMeasure R]
    (a : Measure ComparisonStream) :
    CountablyGeneratedAC (comparisonExampleRow (R:=R)) a↔a≪R := by
  refine ⟨generated_ac_of_ref (fun i=>i.2.2),?_⟩
  intro h
  exact (CountablyGeneratedAC.generator (comparisonExampleRow (R:=R))
    ⟨R,inferInstance,.rfl⟩).trans_ac h

theorem comparison_example_lifts_full (R : Measure ComparisonStream) [IsProbabilityMeasure R] :
    GeneratedCompleteLiftFamily (comparisonExampleRow (R:=R)) comparisonUnitMark comparisonUnitLaw := by
  intro a _ ha hq
  have am : a univ=1 := by
    have h := congrArg (fun y : Measure Unit=>y univ) hq
    have hme : Measurable (comparisonUnitMark (X:=ComparisonStream)) := measurable_const
    rwa [Measure.map_apply hme MeasurableSet.univ,preimage_univ,show comparisonUnitLaw univ=1 from measure_univ] at h
  exact ⟨⟨a,⟨⟨am⟩,(comparison_example_generated_iff R _).1 ha⟩⟩,rfl⟩

theorem comparison_unit_field_iff {X I : Type*} [MeasurableSpace X] {S : I→Measure X}
    {b : Unit→Cardinal.{0}} (h : ActualBandCardinalField comparisonUnitMark comparisonUnitLaw S b)
    (κ : Cardinal.{0}) : κ∈actualBandRowSizes comparisonUnitMark comparisonUnitLaw S univ ↔ κ≤b () := by
  rw [h univ MeasurableSet.univ κ]
  by_cases h : κ≤b ()
  · simp [h]
  · simp [h]

theorem comparison_unit_rows_le_countable {X I : Type*} [MeasurableSpace X] {S : I→Measure X}
    (R : Measure X) [IsFiniteMeasure R] (sr : ∀ i,S i≪R)
    {κ : Cardinal.{0}} (h : κ∈actualBandRowSizes comparisonUnitMark comparisonUnitLaw S univ) :
    κ≤ℵ₀ := by
  obtain ⟨T,v,hT,hv,hsep⟩ := h
  have nz (i : T) : v i≠0 := by
    intro e
    have h := (hv i).2.2
    rw [e,Measure.map_zero,Measure.restrict_univ] at h
    have h' := congrArg (fun u : Measure Unit=>u univ) h
    simp only [Measure.coe_zero,Pi.zero_apply,measure_univ,zero_ne_one] at h'
  have hc := countable_nonzero_singular_finite_bank R v (fun i=>(hv i).1)
    (fun i=>generated_ac_of_ref sr (hv i).2.1) hsep
  let _ : Countable {i | v i≠0} := hc.to_subtype
  have e (i : T) : i∈{i | v i≠0} := nz i
  let inj (i : T) : {i | v i≠0} := ⟨i,e i⟩
  let _ : Countable T := (show Injective inj from fun _ _ h=>congrArg Subtype.val h).countable
  exact hT ▸ Cardinal.mk_le_aleph0_iff.2 inferInstance

theorem comparison_unit_row_present {X I : Type*} [MeasurableSpace X] {S : I→Measure X}
    (i : I) [IsProbabilityMeasure (S i)] :
    (1 : Cardinal.{0}) ∈ actualBandRowSizes comparisonUnitMark comparisonUnitLaw S univ := by
  refine ⟨Unit,fun _=>S i,by simp,
    fun _=>⟨inferInstance,CountablyGeneratedAC.generator S i,?_⟩,?_⟩
  · rw [comparison_unit_mark_mass,measure_univ,Measure.restrict_univ,one_smul]
    rfl
  · rintro ⟨⟩ ⟨⟩ h
    exact (h rfl).elim

theorem comparison_no_rows_if_no_generators {X I : Type*} [MeasurableSpace X]
    {S : I→Measure X} (hz : ∀ i,S i=0) {b : Unit→Cardinal.{0}}
    (hb : ActualBandCardinalField comparisonUnitMark comparisonUnitLaw S b) : b ()=0 := by
  apply le_antisymm ?_ bot_le
  by_contra! hp
  have h : (1:Cardinal.{0})∈actualBandRowSizes comparisonUnitMark comparisonUnitLaw S univ :=
    (comparison_unit_field_iff hb _).2 (Cardinal.one_le_iff_ne_zero.2 hp.ne')
  obtain ⟨T,r,hT,hr,_⟩ := h
  have htn : Nonempty T := Cardinal.mk_ne_zero_iff.1 (by rw [hT]; exact one_ne_zero)
  obtain ⟨i⟩ := htn
  have e := generated_ac_of_ref (R:=0) (fun j=>by rw [hz j]) (hr i).2.1
  have zero : r i=0 := Measure.absolutelyContinuous_zero_iff.1 e
  have m := congrArg (fun y : Measure Unit=>y univ) (hr i).2.2
  rw [zero,Measure.map_zero,Measure.restrict_univ,Measure.coe_zero,Pi.zero_apply,measure_univ] at m
  exact zero_ne_one m

#print axioms comparison_example_lifts_full
#print axioms comparison_unit_field_iff
#print axioms comparison_unit_rows_le_countable
#print axioms comparison_no_rows_if_no_generators
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
