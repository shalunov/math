import PrintedRawMissingFairSplit841

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.MissingMass
noncomputable section

theorem first_split_fair : fairHaar.map (Prod.fst∘split)=fairHaar := by
  rw [←Measure.map_map measurable_fst split_continuous.measurable,split_fair_independent]
  exact (measurePreserving_fst (μ:=fairHaar) (ν:=fairHaar)).map_eq

theorem second_split_fair : fairHaar.map (Prod.snd∘split)=fairHaar := by
  rw [←Measure.map_map measurable_snd split_continuous.measurable,split_fair_independent]
  exact (measurePreserving_snd (μ:=fairHaar) (ν:=fairHaar)).map_eq

theorem horizontal_iUnion {X I : Type*} (S : I→Set (Tape×X)) (t : X) :
    horizontal (⋃ i,S i) t=⋃ i,horizontal (S i) t := by ext r; simp [horizontal]

def testMajorant (T : ℕ→RawHitTest) : RawHitTest where
  levels n := ⋃ i,(T i).levels (n+i+1)
  open_levels n := isOpen_iUnion (fun i=>(T i).open_levels _)
  budget_levels n t := by
    rw [horizontal_iUnion]
    exact (measure_iUnion_le _).trans
      ((ENNReal.tsum_le_tsum (fun i=>(T i).budget_levels _ _)).trans_eq (budget_geometric_tail n))

theorem testMajorant_contains (T : ℕ→RawHitTest) (i : ℕ) :
    (T i).carrier⊆(testMajorant T).carrier := by
  intro z hz
  apply mem_iInter.mpr
  intro n
  exact mem_iUnion.mpr ⟨i,mem_iInter.mp hz (n+i+1)⟩

def testPairMajorant (T U : RawHitTest) : RawHitTest :=
  testMajorant (fun n=>if n=0 then T else U)

theorem testPairMajorant_left (T U : RawHitTest) :
    T.carrier⊆(testPairMajorant T U).carrier := by
  simpa [testPairMajorant] using testMajorant_contains (fun n=>if n=0 then T else U) 0

theorem testPairMajorant_right (T U : RawHitTest) :
    U.carrier⊆(testPairMajorant T U).carrier := by
  simpa [testPairMajorant] using testMajorant_contains (fun n=>if n=0 then T else U) 1

def testPullTape (T : RawHitTest) (f : Tape→Tape) (hf : Continuous f)
    (pres : fairHaar.map f=fairHaar) : RawHitTest where
  levels n := (Prod.map f id)⁻¹' T.levels n
  open_levels n := (T.open_levels n).preimage (hf.prodMap continuous_id)
  budget_levels n t := by
    change fairHaar (f ⁻¹' horizontal (T.levels n) t)≤budget n
    have h : MeasurableSet (horizontal (T.levels n) t) :=
      (T.open_levels n).measurableSet.preimage (measurable_id.prodMk measurable_const)
    rw [←Measure.map_apply hf.measurable h,pres]
    exact T.budget_levels n t

theorem testPullTape_carrier (T : RawHitTest) (f : Tape→Tape) (hf : Continuous f)
    (pres : fairHaar.map f=fairHaar) :
    (testPullTape T f hf pres).carrier=(Prod.map f id)⁻¹' T.carrier := by
  simp only [RawHitTest.carrier,testPullTape,preimage_iInter]

def testCombineSplit (T : RawHitTest) : RawHitTest :=
  testPairMajorant (testPullTape T (Prod.fst∘split) (continuous_fst.comp split_continuous) first_split_fair)
    (testPullTape T (Prod.snd∘split) (continuous_snd.comp split_continuous) second_split_fair)

def testImage {Y : Type*} (q : Tape→QuotientCarrier Y) (T : RawHitTest) (r : Tape) :
    Set (QuotientCarrier Y) := q '' vertical T.carrier r

theorem testImage_mono {Y : Type*} (q : Tape→QuotientCarrier Y) {T U : RawHitTest}
    (e : T.carrier⊆U.carrier) (r : Tape) : testImage q T r⊆testImage q U r :=
  image_mono (fun _ h=>e h)

theorem testCombineSplit_image {Y : Type*} (q : Tape→QuotientCarrier Y) (T : RawHitTest) (r : Tape) :
    testImage q T (split r).1 ∪ testImage q T (split r).2⊆testImage q (testCombineSplit T) r := by
  let A := testPullTape T (Prod.fst∘split) (continuous_fst.comp split_continuous) first_split_fair
  let B := testPullTape T (Prod.snd∘split) (continuous_snd.comp split_continuous) second_split_fair
  have ha : testImage q A r=testImage q T (split r).1 := by
    unfold A testImage vertical
    rw [testPullTape_carrier]
    rfl
  have hb : testImage q B r=testImage q T (split r).2 := by
    unfold B testImage vertical
    rw [testPullTape_carrier]
    rfl
  rw [←ha,←hb]
  exact union_subset (testImage_mono q (testPairMajorant_left A B) r)
    (testImage_mono q (testPairMajorant_right A B) r)

theorem test_null_column (T : RawHitTest) (t : Tape) :
    fairHaar (horizontal T.carrier t)=0 := by
  have b (n) : fairHaar (horizontal T.carrier t)≤budget n :=
    (measure_mono (show horizontal T.carrier t⊆horizontal (T.levels n) t from
      fun _ hr=>mem_iInter.mp hr n)).trans (T.budget_levels n t)
  by_contra hn
  exact budget_tsum_finite (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α:=ℕ) hn).symm.trans_le
    (ENNReal.tsum_le_tsum b)))

theorem testImage_each_class_null {Y : Type*} (q : Tape→QuotientCarrier Y)
    (count : ∀ y,(q⁻¹' {y}).Countable) (T : RawHitTest) (y : QuotientCarrier Y) :
    fairHaar {r | y∈testImage q T r}=0 := by
  let Q := q⁻¹' {y}
  let _ : Countable Q := (count y).to_subtype
  have eq : {r | y∈testImage q T r}=⋃ t : Q,horizontal T.carrier t.val := by
    ext r
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mem_iUnion.mpr ⟨⟨t,rfl⟩,ht⟩
    · intro h
      obtain ⟨t,ht⟩ := mem_iUnion.mp h
      exact ⟨t.val,ht,t.property⟩
  rw [eq]
  exact measure_iUnion_null (fun t=>test_null_column T t.val)

theorem raw_completion_lintegral (ρ : Measure Tape) {f : Tape→ℝ≥0∞} (hf : AEMeasurable f ρ) :
    ∫⁻ r,f r ∂ρ.completion=∫⁻ r,f r ∂ρ := by
  let forget : NullMeasurableSpace Tape ρ→Tape := id
  have hm : Measurable forget := fun _ hS=>MeasurableSet.nullMeasurableSet hS
  have e : ρ.completion.map forget=ρ := by
    apply Measure.ext
    intro S hS
    exact (Measure.map_apply hm hS).trans (Measure.completion_apply ρ S)
  have hh : AEMeasurable f (ρ.completion.map forget) := e.symm ▸ hf
  calc
    (∫⁻ r,f r ∂ρ.completion) = ∫⁻ r,f r ∂ρ.completion.map forget :=
      (lintegral_map' hh hm.aemeasurable).symm
    _ = _ := congrArg (fun μ : Measure Tape=>∫⁻ r,f r ∂μ) e

theorem rawPush_lintegral (ad : RawTapeDeterminacy) {Y : Type*} (q : Tape→QuotientCarrier Y)
    (ρ : Measure Tape) [IsFiniteMeasure ρ] (f : QuotientCarrier Y→ℝ≥0∞) :
    (∫⁻ y,f y ∂rawPush q ρ)=∫⁻ t,f (q t) ∂ρ := by
  have hf : Measurable f := fun B _=>quotient_measurable (f⁻¹' B)
  rw [rawPush,lintegral_map hf (rawPush_measurable q
    (rawTraceCompletion_from_concrete_budget_determinacy q (rawTapeDet_trace ad q)) ρ)]
  exact raw_completion_lintegral ρ (rawTapeDet_aemeasurable ad ρ (f∘q))

theorem completed_raw_two_integrals (ad : RawTapeDeterminacy) (ρ : Measure Tape) [IsFiniteMeasure ρ]
    (D : Set (Tape×Tape)) :
    (∫⁻ r,ρ (vertical D r) ∂fairHaar) = ∫⁻ t,fairHaar (horizontal D t) ∂ρ := by
  have h := rawTapeDet_prod_nullMeasurable ad (fairHaar.prod ρ) D
  have hs := rawTapeDet_prod_nullMeasurable ad (ρ.prod fairHaar) (Prod.swap⁻¹' D)
  calc
    (∫⁻ r,ρ (vertical D r) ∂fairHaar) = fairHaar.prod ρ D := (Measure.prod_apply₀ h).symm
    _ = (ρ.prod fairHaar) (Prod.swap⁻¹' D) := by
      have e := Measure.prod_swap (μ:=ρ) (ν:=fairHaar)
      calc
        fairHaar.prod ρ D = ((ρ.prod fairHaar).map Prod.swap) D := congrArg (fun ν=>ν D) e.symm
        _ = (ρ.prod fairHaar) (Prod.swap⁻¹' D) :=
          Measure.map_apply₀ measurable_swap.aemeasurable (e.symm ▸ h)
    _ = _ := Measure.prod_apply₀ hs

theorem represented_fubini (ad : RawTapeDeterminacy) {Y : Type*} (q : Tape→QuotientCarrier Y)
    (σ : Measure (QuotientCarrier Y)) (rep : RawRepresented q σ) (H : Set (Tape×QuotientCarrier Y)) :
    (∫⁻ r,σ (vertical H r) ∂fairHaar) = ∫⁻ y,fairHaar (horizontal H y) ∂σ := by
  obtain ⟨ρ,hρ,rfl⟩ := rep
  let _ : IsFiniteMeasure ρ := hρ
  let D : Set (Tape×Tape) := (Prod.map id q)⁻¹' H
  calc
    (∫⁻ r,rawPush q ρ (vertical H r) ∂fairHaar) = ∫⁻ r,ρ (vertical D r) ∂fairHaar := by
      apply lintegral_congr
      intro r
      exact rawPush_apply q (rawTraceCompletion_from_concrete_budget_determinacy q
        (rawTapeDet_trace ad q)) ρ _
    _ = ∫⁻ t,fairHaar (horizontal D t) ∂ρ := completed_raw_two_integrals ad ρ D
    _ = _ := (rawPush_lintegral ad q ρ (fun y=>fairHaar (horizontal H y))).symm

theorem represented_raw_tests_null (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (count : ∀ y,(q⁻¹' {y}).Countable)
    (σ : Measure (QuotientCarrier Y)) (rep : RawRepresented q σ) :
    NoRawHit q σ := by
  intro T
  let H : Set (Tape×QuotientCarrier Y) := {z | z.2∈testImage q T z.1}
  have h : (∫⁻ r,σ (testImage q T r) ∂fairHaar)=0 := by
    rw [show (fun r=>σ (testImage q T r))=(fun r=>σ (vertical H r)) from rfl,
      represented_fubini ad q σ rep H]
    have eq (y) : fairHaar (horizontal H y)=0 := testImage_each_class_null q count T y
    simp only [eq,lintegral_zero]
  exact (lintegral_eq_zero_iff' (rawTapeDet_aemeasurable ad fairHaar _)).mp h

#print axioms testMajorant_contains
#print axioms testImage_each_class_null
#print axioms represented_fubini
#print axioms represented_raw_tests_null
end
end InvariantsUniversality.Chapter8.MissingMass
