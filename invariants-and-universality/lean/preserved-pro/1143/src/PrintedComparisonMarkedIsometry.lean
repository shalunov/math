module
public import PrintedComparisonCumulativeEquivalence
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal NNReal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y}
variable [∀ i,IsFiniteMeasure (G i)] [Nonempty I]

theorem finiteBandRest_scalar {K : Type*} (R : K→Measure W) [∀ k,IsFiniteMeasure (R k)]
    (a : ℝ≥0) (u : Measure W) [IsFiniteMeasure u] :
    finiteBandRest R (a•u)=a•finiteBandRest R u := by
  refine finiteBandRest_eq_of_split R ?_
    ((finiteBandPart_mem R u).smul (a:ENNReal))
    (fun i=>(finiteBandRest_singular R u i).mono_ac
      ((Measure.AbsolutelyContinuous.refl _).smul_left (a:ENNReal)) (Measure.AbsolutelyContinuous.refl _))
  change a•finiteBandPart R u+a•finiteBandRest R u=a•u
  rw [← smul_add,finiteBandPart_add_rest]

theorem marked_section_to_full_split (mp : Measurable p) (mq : Measurable q)
    {μ : Measure Y} [IsFiniteMeasure μ] (hG : ∀ i,(G i).map p=μ) (hH : ∀ j,(H j).map q=μ)
    (T : I→Measure W) [∀ i,IsFiniteMeasure (T i)] (hT : ∀ i,CountablyGeneratedAC H (T i))
    {read : (ν : Measure W) → [IsFiniteMeasure ν] → Measure X}
    {put : (ν : Measure X) → [IsFiniteMeasure ν] → Measure W}
    (hD : MarkedGlobalPositiveDecoderSpec G T p q read)
    (hI : MarkedGlobalLinearSectionSpec G T p q read put) :
    Nonempty (ActualMarkedPositiveSplit G H p q) := by
  classical
  let A := hI.toPositiveArrow
  let B := hD.toPositiveArrow mp mq
  let i₀ : I := Classical.choice inferInstance
  let γ := G i₀
  let put' (x : SourcePositiveL1 G) : SourcePositiveL1 H :=
    let _ := x.2.1
    ⟨A.map x.1,A.finite _ x.2.2,(A.mem _ x.2.2).of_generators hT⟩
  let t (x : SourcePositiveL1 H) : Measure W :=
    let _ := x.2.1
    finiteBandPart T x.1
  let r (x : SourcePositiveL1 H) : Measure W :=
    let _ := x.2.1
    finiteBandRest T x.1
  have ft (x : SourcePositiveL1 H) : IsFiniteMeasure (t x) := by
    let _ := x.2.1
    exact isFiniteMeasure_of_le _ (finiteBandPart_le T x.1)
  have fr (x : SourcePositiveL1 H) : IsFiniteMeasure (r x) := by
    let _ := x.2.1
    exact isFiniteMeasure_of_le _ (finiteBandRest_le T x.1)
  have mt (x : SourcePositiveL1 H) : CountablyGeneratedAC T (t x) :=
    let _ := x.2.1
    finiteBandPart_mem T x.1
  have hr (x : SourcePositiveL1 H) : (r x).map q≪γ.map p := by
    let _ := x.2.1
    have all : x.1.map q≪μ := by
      obtain ⟨K,hK,ac⟩ := x.2.2
      let _ : Countable K := hK.to_subtype
      have em : (Measure.sum fun j : K=>H j.1).map q ≪ μ := by
        rw [Measure.map_sum mq.aemeasurable]
        exact Measure.absolutelyContinuous_sum_left fun j=>(hH j.1).symm ▸ Measure.AbsolutelyContinuous.refl _
      exact (ac.map mq).trans em
    exact (Measure.map_mono (finiteBandRest_le T x.1) mq).absolutelyContinuous.trans
      (show x.1.map q≪γ.map p from (hG i₀).symm ▸ all)
  let main (x : SourcePositiveL1 H) : SourcePositiveL1 G :=
    let _ := ft x
    ⟨B.map (t x),B.finite _ (mt x),B.mem _ (mt x)⟩
  let fill (x : SourcePositiveL1 H) : SourcePositiveL1 G :=
    let _ := fr x
    ⟨physicalFactorLift p γ ((r x).map q),
      physicalFactorLift_finite mp _ _ (hr x),
      (CountablyGeneratedAC.generator G i₀).trans_ac (physicalFactorLift_ac _ _ _)⟩
  let read' (x : SourcePositiveL1 H) := (main x).add (fill x)
  have mainval (x : SourcePositiveL1 H) : (main x).1= (let _ := ft x; B.map (t x)) := rfl
  have fval (x : SourcePositiveL1 H) : (fill x).1=physicalFactorLift p γ ((r x).map q) := rfl
  refine ⟨⟨put',read',?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    let _ := x.2.1
    let _ : IsFiniteMeasure (A.map x.1) := A.finite _ x.2.2
    have hh := A.mem _ x.2.2
    have e1 : t (put' x)=A.map x.1 :=
      le_antisymm (finiteBandPart_le T _) (finiteBandPart_greatest T hh le_rfl)
    have e2 : r (put' x)=0 := finiteBandRest_eq_zero_of_mem T _ hh
    have hm : (main (put' x)).1=x.1 :=
      (mainval _).trans ((finiteDecoder_congr (D:=B.map) _ _ e1).trans (hI.recover _ x.2.2))
    have hf : (fill (put' x)).1=0 := by
      rw [fval,e2,Measure.map_zero]
      simpa only [zero_smul] using physicalFactorLift_smul mp γ (0:ℝ≥0) (0:Measure Y)
    apply Subtype.ext
    change (main (put' x)).1+(fill (put' x)).1=x.1
    rw [hm,hf,add_zero]
  · intro x y
    let _ := x.2.1
    let _ := y.2.1
    exact Subtype.ext (A.add x.1 y.1)
  · intro a x
    let _ := x.2.1
    exact Subtype.ext (A.smul a x.1)
  · intro x y
    let _ := x.2.1
    let _ := y.2.1
    let _ := ft x
    let _ := ft y
    let _ := fr x
    let _ := fr y
    have e1 : t (x.add y)=t x+t y := finiteBandPart_add T x.1 y.1
    have e2 : r (x.add y)=r x+r y := finiteBandRest_add T x.1 y.1
    have em : (main (x.add y)).1=(main x).1+(main y).1 :=
      (mainval _).trans ((finiteDecoder_congr (D:=B.map) _ _ e1).trans (B.add _ _))
    have ef : (fill (x.add y)).1=(fill x).1+(fill y).1 := by
      rw [fval,fval,fval,e2,Measure.map_add _ _ mq,physicalFactorLift_add mp]
    apply Subtype.ext
    change (main (x.add y)).1+(fill (x.add y)).1=((main x).1+(fill x).1)+((main y).1+(fill y).1)
    rw [em,ef]
    ac_rfl
  · intro a x
    let _ := x.2.1
    let _ := ft x
    let _ := fr x
    have e1 : t (x.smul a)=a•t x := finiteBandPart_smul_nnreal T x.1 a
    have e2 : r (x.smul a)=a•r x := finiteBandRest_scalar T a x.1
    have em : (main (x.smul a)).1=a•(main x).1 :=
      (mainval _).trans ((finiteDecoder_congr (D:=B.map) _ _ e1).trans (B.smul _ _))
    have ef : (fill (x.smul a)).1=a•(fill x).1 := by
      rw [fval,fval,e2,Measure.map_smul a mq.aemeasurable,physicalFactorLift_smul mp]
    apply Subtype.ext
    change (main (x.smul a)).1+(fill (x.smul a)).1=a•((main x).1+(fill x).1)
    rw [em,ef,smul_add]
  · intro x
    let _ := x.2.1
    exact hI.base _ x.2.2
  · intro x
    let _ := x.2.1
    let _ := ft x
    let _ := fr x
    change ((main x).1+(fill x).1).map p=x.1.map q
    have hm : (main x).1.map p=(t x).map q := hD.base _ (mt x)
    have hf : (fill x).1.map p=(r x).map q := physicalFactorLift_readback mp _ _ (hr x)
    rw [Measure.map_add _ _ mp,hm,hf,← Measure.map_add _ _ mq]
    exact congrArg (Measure.map q) (finiteBandPart_add_rest T x.1)
  · intro a b h
    let _ := a.2.1
    let _ := b.2.1
    let _ := A.finite a.1 a.2.2
    let _ := A.finite b.1 b.2.2
    have he : (A.map a.1)⊓(A.map b.1)=0 := by
      have e : a.1⊓b.1=0 := (Measure.mutuallySingular_iff_disjoint.1 h).eq_bot
      exact (hI.inf mp mq hD _ _ a.2.2 b.2.2).symm.trans
        ((finiteDecoder_congr (D:=A.map) _ _ e).trans A.zero)
    exact Measure.mutuallySingular_iff_disjoint.2 (disjoint_iff.2 he)

theorem marked_isometric_laws_yield_full_split (mp : Measurable p) (mq : Measurable q)
    {μ : Measure Y} [IsFiniteMeasure μ] (hG : ∀ i,(G i).map p=μ) (hH : ∀ j,(H j).map q=μ)
    (hFull : GeneratedCompleteLiftFamily G p μ)
    (T : I→Measure W) (h : MarkedIsometricLawFamily G H p q μ T) :
    Nonempty (ActualMarkedPositiveSplit G H p q) := by
  classical
  let _ : ∀ i,IsFiniteMeasure (T i) := fun i=>(h.1 i).1
  obtain ⟨D,A,_,hD,hA,_,_,_⟩ := original_marked_global_decoder_section_stitch G T mp mq μ hG
    (fun i=>(h.1 i).2.2) hFull (generatedComplete_implies_paste G mp μ hG hFull) h.2.1 h.2.2
    (Classical.choice inferInstance)
  exact marked_section_to_full_split mp mq hG hH T (fun i=>(h.1 i).2.1) hD hA

theorem printed_11_4_2_c_iff_marked_isometric_laws [Nonempty J]
    (mp : Measurable p) (mq : Measurable q) (μ : Measure Y) [IsFiniteMeasure μ]
    (hG : ∀ i,(G i).map p=μ) (hH : ∀ j,(H j).map q=μ)
    (hFull : GeneratedCompleteLiftFamily G p μ) (cG cH : Cardinal.{u}→Y→Cardinal.{u})
    (hcG : PrintedTailFields p G μ cG) (hcH : PrintedTailFields q H μ cH) :
    (∀ κ,∀ᵐ x∂μ,cG κ x≤cH κ x)↔∃ S : I→Measure W,MarkedIsometricLawFamily G H p q μ S := by
  rw [printed_11_4_2_c_iff_split mp mq μ hG hH cG cH hcG hcH]
  exact ⟨fun ⟨D⟩=>D.isometricFamily mp mq μ hG,
    fun ⟨S,hS⟩=>marked_isometric_laws_yield_full_split mp mq hG hH hFull S hS⟩

#print axioms marked_isometric_laws_yield_full_split
#print axioms printed_11_4_2_c_iff_marked_isometric_laws
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
