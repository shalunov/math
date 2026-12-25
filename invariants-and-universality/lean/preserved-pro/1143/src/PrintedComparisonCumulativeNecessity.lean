module
public import ProjectedRelativeType
public import PrintedComparisonCumulativeSufficiency
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y}
variable (M : MarkedBandLatticeArrow G H p q) (mp : Measurable p) (mq : Measurable q)
include mp mq in
theorem MarkedBandLatticeArrow.map_absolutelyContinuous {a b : Measure X}
    [IsFiniteMeasure a] [IsFiniteMeasure b] (hB : CountablyGeneratedAC G b) (h : a≪b) :
    M.arrow.map a≪M.arrow.map b := by
  let f := a.rnDeriv b
  let C (n : ℕ) := {x | f x ≤ (↑(n+1) : ENNReal)}
  let E (n : ℕ) := disjointed C n
  have mC (n : ℕ) : MeasurableSet (C n) := measurableSet_le (Measure.measurable_rnDeriv a b) measurable_const
  have mE (n : ℕ) : MeasurableSet (E n) := MeasurableSet.disjointed mC n
  have cover : ∀ᵐ x∂a,x∈⋃ n,E n := by
    rw [show (⋃ n,E n)=⋃ n,C n from iUnion_disjointed]
    filter_upwards [h.ae_le (Measure.rnDeriv_lt_top a b)] with x hx
    apply mem_iUnion.mpr
    by_contra! hh
    have hz : (∞:ENNReal)≤f x := by
      rw [← ENNReal.iSup_natCast]
      exact iSup_le fun n=>(show (↑n:ENNReal)≤↑(n+1) by exact_mod_cast Nat.le_succ n).trans
        (le_of_not_ge (show ¬f x≤(↑(n+1):ENNReal) from hh n))
    exact (not_lt_of_ge hz) hx
  let w (n : ℕ) := a.restrict (E n)
  have hs : Measure.sum w=a := (Measure.restrict_iUnion (disjoint_disjointed C) mE).symm.trans
    (Measure.restrict_eq_self_of_ae_mem cover)
  let _ : IsFiniteMeasure (Measure.sum w) := by rw [hs]; infer_instance
  have hSum : CountablyGeneratedAC G (Measure.sum w) := hs ▸ hB.trans_ac h
  have hN (n : ℕ) : M.arrow.map (w n)≪M.arrow.map b := by
    let c : ℝ≥0 := ↑(n+1)
    have hm : b.withDensity f=a := Measure.withDensity_rnDeriv_eq _ _ h
    have hW : w n≤c•b := by
      change a.restrict (E n)≤c•b
      rw [← hm,restrict_withDensity (mE n)]
      have hle : (b.restrict (E n)).withDensity f≤
          (b.restrict (E n)).withDensity (fun _=>(c:ENNReal)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem (μ:=b) (mE n)] with x hx
        have ht := (disjointed_le C n) hx
        change f x≤(↑(n+1):ENNReal) at ht
        simpa only [c,ENNReal.coe_natCast] using ht
      refine hle.trans ?_
      rw [withDensity_const]
      exact smul_le_smul_left (c:ENNReal) Measure.restrict_le_self
    exact ((arrow_positive_mono_general M.arrow hW).trans_eq (M.arrow.smul c b)).absolutelyContinuous.trans
      ((Measure.AbsolutelyContinuous.refl _).smul_left (c:ENNReal))
  have he := (finiteDecoder_congr (D:=M.arrow.map) _ _ hs.symm).trans (M.map_sum mp mq w hSum)
  exact he.symm ▸ Measure.absolutelyContinuous_sum_left hN

include mp mq in
theorem MarkedBandLatticeArrow.maps_generating_control {L : Type*} (U : L→Measure X)
    [∀ i,IsFiniteMeasure (U i)] (hU : ∀ i,CountablyGeneratedAC G (U i))
    (a : Measure X) [IsFiniteMeasure a] (ha : CountablyGeneratedAC U a) :
    CountablyGeneratedAC (fun i=>M.arrow.map (U i)) (M.arrow.map a) := by
  obtain ⟨w,hw,hpieces⟩ := generatedAC_principal_pieces U a ha
  let _ : IsFiniteMeasure (Measure.sum w) := by rw [hw]; infer_instance
  let _ : ∀ n,IsFiniteMeasure (w n) := fun n=>isFiniteMeasure_of_le _ (Measure.le_sum w n)
  have hSum : CountablyGeneratedAC G (Measure.sum w) := hw ▸ ha.of_generators hU
  let v (i : L) := M.arrow.map (U i)
  have dit (n : ℕ) : CountablyGeneratedAC v (M.arrow.map (w n)) := by
    rcases hpieces n with hz | ⟨i,hi⟩
    · rw [(finiteDecoder_congr (D:=M.arrow.map) _ _ hz).trans M.arrow.zero]
      exact CountablyGeneratedAC.zero _
    · exact (CountablyGeneratedAC.generator v i).trans_ac (M.map_absolutelyContinuous mp mq (hU i) hi)
  have hm := (finiteDecoder_congr (D:=M.arrow.map) _ _ hw.symm).trans (M.map_sum mp mq w hSum)
  exact hm.symm ▸ CountablyGeneratedAC.sum dit

variable {μ : Measure Y} [IsFiniteMeasure μ]

include mp mq in
omit [IsFiniteMeasure μ] in
theorem MarkedBandLatticeArrow.source_homogeneous_maps_to_eligible_bank
    (R : OriginalFibreBank q mq μ)
    (hR : ∀ w : Measure W,IsFiniteMeasure w→(CountablyGeneratedAC H w↔CountablyGeneratedAC R.row w))
    (a : Measure X) [IsFiniteMeasure a] (ha : CountablyGeneratedAC G a)
    {σ κ : Cardinal.{u}} (hκ : κ≤σ)
    (hs : RelativelyHomogeneous a (OriginalObservableSpace p) univ σ) :
    CountablyGeneratedAC (fun j : {j : R.slots // κ≤R.type j}=>R.row j.1) (M.arrow.map a) := by
  let b := M.arrow.map a
  let _ : IsFiniteMeasure b := M.arrow.finite a ha
  let _ : ∀ j,IsFiniteMeasure (R.row j) := R.finite
  have hb := (hR b (M.arrow.finite a ha)).1 (M.arrow.mem a ha)
  have sep (j : R.slots) (h : ¬κ≤R.type j) : b.MutuallySingular (R.row j) := by
    let V (_ : Unit) := R.row j
    let P := finiteBandPart V b
    have h0 : P=0 := by
      by_contra ne
      have ac : P≪R.row j := by
        obtain ⟨A,hA,hP⟩ := finiteBandPart_mem V b
        exact hP.trans (Measure.absolutelyContinuous_sum_left fun _=>Measure.AbsolutelyContinuous.refl _)
      exact h (hκ.trans (M.projected_relative_type_le mp mq a (R.row j) ha hs (R.homogeneous j)
        (bandCarrier V b) (bandCarrier_measurable V b) ac ne))
    have e := finiteBandPart_add_rest V b
    change P+finiteBandRest V b=b at e
    rw [h0,zero_add] at e
    exact e ▸ finiteBandRest_singular V b ()
  let V (j : {j : R.slots // κ≤R.type j}) := R.row j.1
  let _ : ∀ j,IsFiniteMeasure (V j) := fun j=>R.finite j.1
  let r := finiteBandRest V b
  have hrr : r.MutuallySingular r := by
    apply ((hb.mono (finiteBandRest_le V b)).singular_of_each)
    intro j
    by_cases hj : κ≤R.type j
    · exact (finiteBandRest_singular V b ⟨j,hj⟩).symm
    · exact ((sep j hj).mono (finiteBandRest_le V b) le_rfl).symm
  have zr := (Measure.MutuallySingular.self_iff r).1 hrr
  have eq := finiteBandPart_add_rest V b
  change finiteBandPart V b+r=b at eq
  rw [zr,add_zero] at eq
  change CountablyGeneratedAC V b
  rw [← eq]
  exact finiteBandPart_mem V b

omit [IsFiniteMeasure μ] in
theorem actual_printed_fields_order_of_rows {c d : Y→Cardinal.{u}}
    {P : I→Measure X} {Q : J→Measure W}
    (hP : PrintedLocalCardinalField p μ P c) (hQ : PrintedLocalCardinalField q μ Q d)
    (h : ∀ E : Set Y,MeasurableSet E→actualBandRowSizes.{u} p μ P E⊆actualBandRowSizes.{u} q μ Q E) :
    ∀ᵐ x∂μ,c x≤d x := by
  let K := range c
  let _ : Countable K := hP.countable.to_subtype
  have bands (k : K) : ∀ᵐ x∂μ,k.1≤c x→k.1≤d x := by
    obtain ⟨me,yes,_⟩ := hP.largest k.1
    have hz := (hQ.threshold _ me _).1 (h _ me yes)
    apply ae_iff.2
    have e : {x | ¬(k.1≤c x→k.1≤d x)} = {x | k.1≤c x}\{x | k.1≤d x} := by
      ext x
      simp only [mem_ofPred_eq,Set.mem_sdiff]
      tauto
    rw [e]
    exact hz
  filter_upwards [ae_all_iff.2 bands] with x hx
  exact hx ⟨c x,mem_range_self x⟩ le_rfl

include M mp mq in
theorem printed_11_4_2_c_necessity
    [Nonempty J] (hH : ∀ j,(H j).map q=μ)
    (cG cH : Cardinal.{u}→Y→Cardinal.{u})
    (hcG : PrintedTailFields p G μ cG) (hcH : PrintedTailFields q H μ cH)
    (κ : Cardinal.{u}) : ∀ᵐ x∂μ,cG κ x≤cH κ x := by
  obtain ⟨R,hR⟩ := actual_original_fibre_bank q mq μ H hH
  let U (i : IntrinsicGeneratedTypeFamily p G (fun a=>κ≤a)) := i.1
  let V (j : {j : R.slots // κ≤R.type j}) := R.row j.1
  let E (j : IntrinsicGeneratedTypeFamily q H (fun a=>κ≤a)) := j.1
  let _ : ∀ i,IsFiniteMeasure (U i) := fun i=>i.2.1
  have uG (i : IntrinsicGeneratedTypeFamily p G (fun a=>κ≤a)) : CountablyGeneratedAC G (U i) :=
    i.2.2.1
  have all (i : IntrinsicGeneratedTypeFamily p G (fun a=>κ≤a)) :
      CountablyGeneratedAC E (M.arrow.map (U i)) := by
    obtain ⟨σ,hσ,hs⟩ := i.2.2.2
    exact (intrinsicTypeBand_eq_selected_original_bank H R hR (fun a=>κ≤a) _).mp
      (M.source_homogeneous_maps_to_eligible_bank mp mq R hR (U i) (uG i) hσ hs)
  apply actual_printed_fields_order_of_rows (hcG κ) (hcH κ)
  intro A mA k
  rintro ⟨K,w,ww,hw,d⟩
  let _ : ∀ i,IsFiniteMeasure (w i) := fun i=>(hw i).1
  have wt (i : K) := (hw i).2.1
  have wg (i : K) := (wt i).of_generators uG
  exact ⟨K,fun i=>M.arrow.map (w i),ww,fun i=>⟨M.arrow.finite _ (wg i),
    (M.maps_generating_control mp mq U uG _ (wt i)).of_generators all,
    (M.mark (w i) (wg i)).trans (hw i).2.2⟩,
    fun i j hij=>M.singular _ _ (wg i) (wg j) (d hij)⟩

#print axioms printed_11_4_2_c_necessity
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
