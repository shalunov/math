module
public import PrintedComparisonCounterexampleFields
public import PrintedComparisonExactClassification
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsUniversality.Transport.Transfer (fair)

def comparisonCoinLaw : Measure ComparisonStream := fair ℕ

def comparisonNamedPoint : ComparisonStream := fun _=>false

def comparisonCoinPlusPoint : Measure ComparisonStream :=
  (1/2 : ENNReal) • comparisonCoinLaw+(1/2 : ENNReal) • Measure.dirac comparisonNamedPoint

instance : IsProbabilityMeasure comparisonCoinLaw := inferInstanceAs (IsProbabilityMeasure (fair ℕ))

instance : IsProbabilityMeasure comparisonCoinPlusPoint := by
  constructor
  simp only [comparisonCoinPlusPoint,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,ENNReal.add_halves]

theorem comparison_coin_ac_in_mix : comparisonCoinLaw≪comparisonCoinPlusPoint :=
  (Measure.absolutelyContinuous_smul (by norm_num : (1/2:ENNReal)≠0)).trans
    (Measure.le_add_right le_rfl).absolutelyContinuous

theorem comparison_point_ac_in_mix : Measure.dirac comparisonNamedPoint≪comparisonCoinPlusPoint :=
  (Measure.absolutelyContinuous_smul (by norm_num : (1/2:ENNReal)≠0)).trans
    (Measure.le_add_left le_rfl).absolutelyContinuous

theorem comparison_coin_null (x : ComparisonStream) : comparisonCoinLaw {x}=0 :=
  InvariantsUniversality.Transport.Transfer.fairStream_nullSingleton.measure_singleton x

theorem comparison_c_field_for_coin_references
    (R : Measure ComparisonStream) [IsProbabilityMeasure R] (hr : comparisonCoinLaw≪R)
    (b c : Cardinal.{0}→Unit→Cardinal.{0})
    (hB : PrintedExactTypeFields comparisonUnitMark (comparisonExampleRow (R:=R)) comparisonUnitLaw b)
    (hC : PrintedTailFields comparisonUnitMark (comparisonExampleRow (R:=R)) comparisonUnitLaw c)
    (hi : ∀ κ,0<κ→∀ x,0<b κ x→ℵ₀≤b κ x)
    (κ : Cardinal.{0}) :
    c κ ()=if κ≤ℵ₀ then ℵ₀ else 0 := by
  let G := comparisonExampleRow (R:=R)
  let T (κ : Cardinal.{0}) (t : IntrinsicGeneratedTypeFamily comparisonUnitMark G (fun a=>κ≤a)) := t.1
  let E (κ : Cardinal.{0}) (t : IntrinsicGeneratedTypeFamily comparisonUnitMark G (fun a=>a=κ)) := t.1
  have hb : PrintedLocalCardinalField comparisonUnitMark comparisonUnitLaw (E ℵ₀) (b ℵ₀) := hB ℵ₀
  have hc : PrintedLocalCardinalField comparisonUnitMark comparisonUnitLaw (T κ) (c κ) := hC κ
  by_cases hκ : κ≤ℵ₀
  · rw [ite_eq_left hκ]
    apply le_antisymm
    · apply comparison_unit_rows_le_countable (S:=T κ) R
      · intro i
        exact (comparison_example_generated_iff R _).1 i.2.2.1
      · exact (comparison_unit_field_iff hc.threshold _).2 le_rfl
    · have hn : comparisonCoinLaw≠0 := by
        intro h
        have hw := congrArg (fun u : Measure ComparisonStream=>u univ) h
        simp only [measure_univ,Measure.coe_zero,Pi.zero_apply,one_ne_zero] at hw
      let s : IntrinsicGeneratedTypeFamily comparisonUnitMark G (fun a=>a=ℵ₀) :=
        ⟨comparisonCoinLaw,inferInstance,(comparison_example_generated_iff R _).2 hr,
          ℵ₀,rfl,comparison_diffuse_homogeneous _ hn comparison_coin_null⟩
      let _ : IsProbabilityMeasure (E ℵ₀ s) := inferInstanceAs (IsProbabilityMeasure comparisonCoinLaw)
      have hpos := (comparison_unit_field_iff hb.threshold _).1 (comparison_unit_row_present s)
      have hn' := hi ℵ₀ Cardinal.aleph0_pos () (zero_lt_one.trans_le hpos)
      obtain ⟨K,v,hv,hv',hsep⟩ := (comparison_unit_field_iff hb.threshold ℵ₀).2 hn'
      apply (comparison_unit_field_iff hc.threshold ℵ₀).1
      refine ⟨K,v,hv,fun i=>⟨(hv' i).1,(hv' i).2.1.of_generators ?_,(hv' i).2.2⟩,hsep⟩
      intro j
      obtain ⟨σ,hσ,hhom⟩ := j.2.2.2
      exact CountablyGeneratedAC.generator (T κ) ⟨j.1,j.2.1,j.2.2.1,σ,(show σ=ℵ₀ from hσ).symm ▸ hκ,hhom⟩
  · rw [ite_eq_right hκ]
    apply comparison_no_rows_if_no_generators (S:=T κ) _ hc.threshold
    intro j
    obtain ⟨σ,hσ,hhom⟩ := j.2.2.2
    have hu := countably_generated_relative_bound j.1 (OriginalObservableSpace comparisonUnitMark) univ
    rw [hhom.2.2 univ subset_rfl MeasurableSet.univ hhom.2.1] at hu
    exact False.elim (hκ (hσ.trans hu))

theorem comparison_exact_zero_diffuse
    (b : Cardinal.{0}→Unit→Cardinal.{0})
    (hB : PrintedExactTypeFields comparisonUnitMark (comparisonExampleRow (R:=comparisonCoinLaw)) comparisonUnitLaw b) :
    b 0 ()=0 := by
  let S := fun t : IntrinsicGeneratedTypeFamily comparisonUnitMark
    (comparisonExampleRow (R:=comparisonCoinLaw)) (fun a=>a=0)=>t.1
  apply comparison_no_rows_if_no_generators (S:=S) _ (hB 0).threshold
  intro t
  obtain ⟨σ,hs,hhom⟩ := t.2.2.2
  have eq := hhom.2.2 univ subset_rfl MeasurableSet.univ hhom.2.1
  obtain ⟨z,hz⟩ := comparison_stream_zero_type_forces_atom t.1 MeasurableSet.univ hhom.2.1 (eq.trans hs)
  exact False.elim (hz (((comparison_example_generated_iff comparisonCoinLaw _).1 t.2.2.1) (comparison_coin_null z)))

theorem comparison_exact_zero_mixed_positive
    (b : Cardinal.{0}→Unit→Cardinal.{0})
    (hB : PrintedExactTypeFields comparisonUnitMark (comparisonExampleRow (R:=comparisonCoinPlusPoint)) comparisonUnitLaw b) :
    0<b 0 () := by
  let S := fun t : IntrinsicGeneratedTypeFamily comparisonUnitMark
    (comparisonExampleRow (R:=comparisonCoinPlusPoint)) (fun a=>a=0)=>t.1
  let z := comparisonNamedPoint
  let s : IntrinsicGeneratedTypeFamily comparisonUnitMark
    (comparisonExampleRow (R:=comparisonCoinPlusPoint)) (fun a=>a=0) :=
    ⟨Measure.dirac z,inferInstance,(comparison_example_generated_iff comparisonCoinPlusPoint _).2
      comparison_point_ac_in_mix,0,rfl,comparison_dirac_homogeneous z⟩
  let _ : IsProbabilityMeasure (S s) := inferInstanceAs (IsProbabilityMeasure (Measure.dirac z))
  exact zero_lt_one.trans_le ((comparison_unit_field_iff (hB 0).threshold _).1
    (comparison_unit_row_present s))

theorem printed_11_4_2_cumulative_counts_not_complete :
    let G := comparisonExampleRow (R:=comparisonCoinLaw)
    let H := comparisonExampleRow (R:=comparisonCoinPlusPoint)
    ∃ bG cG bH cH : Cardinal.{0}→Unit→Cardinal.{0},
      PrintedExactTypeFields comparisonUnitMark G comparisonUnitLaw bG ∧
      PrintedTailFields comparisonUnitMark G comparisonUnitLaw cG ∧
      PrintedExactTypeFields comparisonUnitMark H comparisonUnitLaw bH ∧
      PrintedTailFields comparisonUnitMark H comparisonUnitLaw cH ∧
      cG=cH ∧ bG 0 ()=0 ∧ 0<bH 0 () ∧
      ¬ (∃ T : comparisonExampleLifts comparisonCoinLaw → Measure ComparisonStream,
          MarkedIsometricLawFamily G H comparisonUnitMark comparisonUnitMark comparisonUnitLaw T ∧
          Set.range T=actualLiftSet H comparisonUnitMark comparisonUnitLaw) := by
  let G := comparisonExampleRow (R:=comparisonCoinLaw)
  let H := comparisonExampleRow (R:=comparisonCoinPlusPoint)
  have mp : Measurable (comparisonUnitMark (X:=ComparisonStream)) := measurable_const
  obtain ⟨bG,cG,hBG,hCG,hiG,_⟩ := printed_11_4_1_local_multiplicities comparisonUnitMark mp
    comparisonUnitLaw G (comparison_example_rows_mark _)
  obtain ⟨bH,cH,hBH,hCH,hiH,_⟩ := printed_11_4_1_local_multiplicities comparisonUnitMark mp
    comparisonUnitLaw H (comparison_example_rows_mark _)
  have hG := comparison_exact_zero_diffuse bG hBG
  have hH := comparison_exact_zero_mixed_positive bH hBH
  refine ⟨bG,cG,bH,cH,hBG,hCG,hBH,hCH,?_,hG,hH,?_⟩
  · funext κ x
    cases x
    exact (comparison_c_field_for_coin_references comparisonCoinLaw .rfl bG cG hBG hCG hiG κ).trans
      (comparison_c_field_for_coin_references comparisonCoinPlusPoint comparison_coin_ac_in_mix bH cH hBH hCH hiH κ).symm
  · intro h
    have e := (printed_11_4_2_b_classifies_marked_isometry mp mp comparisonUnitLaw
      (comparison_example_rows_mark _) (comparison_example_rows_mark _)
      (comparison_example_lifts_full _) (comparison_example_lifts_full _) bG bH hBG hBH).2 h 0
    have ee : bG 0 ()=bH 0 () := by
      change ∀ᵐ x ∂Measure.dirac (), bG 0 x=bH 0 x at e
      exact (ae_dirac_iff (p:=fun x : Unit=>bG 0 x=bH 0 x) MeasurableSet.of_discrete).1 e
    exact hH.ne' (ee.symm.trans hG)

#print axioms printed_11_4_2_cumulative_counts_not_complete
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
