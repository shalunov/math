module
public import IntermediateConditionalTrace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal MeasureTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u
variable {X : Type u} [large : MeasurableSpace X]

omit large in
def finiteEventWord (S : Set (Set X)) (w : Finset S) : Set X :=
  {x | ∀ i∈w,x∈(i : Set X)}

omit large in
theorem finiteEventWord_join (S : Set (Set X)) (a b : Finset S) :
    finiteEventWord S (a∪b)=finiteEventWord S a∩finiteEventWord S b := by
  classical
  ext x
  simp only [finiteEventWord,mem_ofPred_eq,mem_inter_iff,Finset.mem_union]
  grind

omit large in
def relativeWordPi (m : MeasurableSpace X) (S : Set (Set X)) : Set (Set X) :=
  {B | ∃ A : Set X,@MeasurableSet X m A ∧ ∃ w : Finset S,B=A∩finiteEventWord S w}

omit large in
theorem relativeWordPi_isPi (m : MeasurableSpace X) (S : Set (Set X)) :
    IsPiSystem (relativeWordPi m S) := by
  intro U hU V hV _
  obtain ⟨A,mA,w,rfl⟩ := hU
  obtain ⟨B,mB,v,rfl⟩ := hV
  classical
  refine ⟨A∩B,mA.inter mB,w∪v,?_⟩
  rw [finiteEventWord_join]
  ext x
  simp only [mem_inter_iff]
  tauto

omit large in
theorem relativeWordPi_univ (m : MeasurableSpace X) (S : Set (Set X)) :
    univ∈relativeWordPi m S :=
  ⟨univ,@MeasurableSet.univ _ m,∅,by simp [finiteEventWord]⟩

omit large in
theorem finiteEventWord_measurable {m : MeasurableSpace X} {S : Set (Set X)}
    (hS : ∀ A∈S,@MeasurableSet X m A) (w : Finset S) :
    @MeasurableSet X m (finiteEventWord S w) := by
  classical
  let _ : MeasurableSpace X := m
  have eq : finiteEventWord S w = ⋂ i : w,(i.1 : Set X) := by
    ext x
    exact ⟨fun h=>mem_iInter.mpr fun i=>h i.1 i.2,fun h i hi=>mem_iInter.mp h ⟨i,hi⟩⟩
  rw [eq]
  exact MeasurableSet.iInter fun i=>hS i.1.1 i.1.2

omit large in
theorem relativeWordPi_generates (m : MeasurableSpace X) (S : Set (Set X)) :
    MeasurableSpace.generateFrom (relativeWordPi m S)=BankField m S := by
  classical
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨A,mA,w,rfl⟩
    exact (MeasurableSpace.measurableSet_generateFrom (Or.inl mA)).inter
      (finiteEventWord_measurable (fun _ h=>MeasurableSpace.measurableSet_generateFrom (Or.inr h)) w)
  · apply MeasurableSpace.generateFrom_le
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    rcases hA with h | h
    · exact ⟨A,h,∅,by simp [finiteEventWord]⟩
    · refine ⟨univ,@MeasurableSet.univ _ m,{⟨A,h⟩},?_⟩
      ext x
      simp [finiteEventWord]

omit large in
theorem finite_word_rational_cardinal_bound {S : Set (Set X)} {κ : Cardinal.{u}}
    (hκ : ℵ₀≤κ) (hS : #S≤κ) : #(Finset S×ℚ)≤κ := by
  have hF : #(Finset S)≤κ := by
    rcases finite_or_infinite S with hfin | hinf
    · let _ : Finite S := hfin
      exact (Cardinal.mk_lt_aleph0 (α:=Finset S)).le.trans hκ
    · let _ : Infinite S := hinf
      simpa only [Cardinal.mk_finset_of_infinite] using hS
  rw [Cardinal.mk_prod]
  exact Cardinal.mul_le_of_le hκ (by simpa using hF) (by simpa using hκ)

theorem ae_eq_events_trim (μ : Measure X) {m : MeasurableSpace X} (hm : m≤large)
    {B V : Set X} (mB : @MeasurableSet X m B) (mV : @MeasurableSet X m V)
    (h : B=ᵐ[μ] V) : B=ᵐ[μ.trim hm] V := by
  have eq : {x | ¬(x∈B)=(x∈V)} = (B\V)∪(V\B) := by
    ext x
    simp only [mem_ofPred_eq,mem_union,Set.mem_sdiff]
    tauto
  change ∀ᵐ x∂μ.trim hm,(x∈B)=(x∈V)
  rw [ae_iff,eq,trim_measurableSet_eq hm ((mB.diff mV).union (mV.diff mB))]
  exact eq ▸ ae_iff.1 h

/-- The ambient relative generator cardinal bounds every closed intermediate
event algebra over the same marked subfield (zero or infinite endpoint). -/
theorem relative_measured_type_intermediate_le (μ : Measure X) [IsFiniteMeasure μ]
    {small mid : MeasurableSpace X} (hsm : small≤mid) (hm : mid≤large)
    (κ : Cardinal.{u}) (hκ : κ=0 ∨ ℵ₀≤κ)
    (ht : relativeMeasuredType (large:=large) μ small univ≤κ) :
    relativeMeasuredType (large:=mid) (μ.trim hm) small univ≤κ := by
  classical
  let _ : MeasurableSpace X := large
  obtain ⟨S,gen,Scard⟩ := (relativeMeasuredType_min (large:=large) μ small univ).1
  have hs : #S≤κ := Scard ▸ ht
  rcases hκ with h0 | hinf
  · have Se : S=∅ := Cardinal.mk_set_eq_zero_iff.mp (le_zero_iff.mp (h0 ▸ hs))
    subst S
    have gen' : RelativeGenerators (large:=mid) (μ.trim hm) small univ ∅ := by
      refine ⟨fun _ h=>False.elim h,fun B mB _=>?_⟩
      obtain ⟨V,mV,hV⟩ := gen.2 B (hm _ mB) (subset_univ _)
      have ms : @MeasurableSet X small V := bankField_empty small ▸ mV
      refine ⟨V,mV,?_⟩
      have hr : B=ᵐ[μ] V := by
        filter_upwards [hV] with x hx
        exact propext (by simpa only [univ_inter] using hx)
      have e : B=ᵐ[μ.trim hm] V := ae_eq_events_trim μ hm mB (hsm _ ms) hr
      filter_upwards [e] with x hx
      simpa only [univ_inter] using iff_of_eq hx
    have hzero := (relativeMeasuredType_min (large:=mid) (μ.trim hm) small univ).2
      ⟨∅,gen',Cardinal.mk_eq_zero _⟩
    rwa [h0]
  let g (w : Finset S) := μ[realEvent (finiteEventWord S w)|mid]
  let U : Set (Set X) := range (fun t : Finset S×ℚ=> g t.1 ⁻¹' Iio (t.2:ℝ))
  let m := BankField small U
  have hU : ∀ V∈U,@MeasurableSet X mid V := by
    rintro _ ⟨⟨w,d⟩,rfl⟩
    exact (stronglyMeasurable_condExp (μ:=μ) (m:=mid) (f:=realEvent (finiteEventWord S w))).measurable
      measurableSet_Iio
  have hM : m≤mid := bankField_le (large:=mid) small hsm U hU
  have hsmall : small≤m := fun _ h=>MeasurableSpace.measurableSet_generateFrom (Or.inl h)
  have gm (w : Finset S) : StronglyMeasurable[m] (g w) := by
    apply Measurable.stronglyMeasurable
    change @Measurable X ℝ m (borel ℝ) (g w)
    rw [Real.borel_eq_generateFrom_Iio_rat]
    apply @measurable_generateFrom X ℝ m (⋃ a : ℚ,{Iio (a:ℝ)}) (g w)
    intro V hv
    obtain ⟨d,hd⟩ := mem_iUnion.mp hv
    obtain rfl := mem_singleton_iff.mp hd
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨(w,d),rfl⟩)
  let B := relativeWordPi small S
  have allB : ∀ V∈B,@MeasurableSet X large V := by
    rintro _ ⟨A,mA,w,rfl⟩
    exact (hm _ (hsm _ mA)).inter (finiteEventWord_measurable gen.1 w)
  have trace : ∀ A : Set X, @MeasurableSet X large A→
      ∃ B' : Set X,@MeasurableSet X (MeasurableSpace.generateFrom B) B' ∧ A=ᵐ[μ] B' := by
    intro A ma
    obtain ⟨V,mV,hV⟩ := gen.2 A ma (subset_univ _)
    refine ⟨V,relativeWordPi_generates small S ▸ mV,?_⟩
    filter_upwards [hV] with x hx
    exact propext (by simpa only [univ_inter] using hx)
  have reading : ∀ A∈B,∃ w : X→ℝ,StronglyMeasurable[m] w ∧ w=ᵐ[μ] μ[realEvent A|mid] := by
    rintro _ ⟨A,mA,w,rfl⟩
    let f := Set.indicator A (g w)
    refine ⟨f,(gm w).indicator (hsmall _ mA),?_⟩
    have e : realEvent (A∩finiteEventWord S w)=A.indicator (realEvent (finiteEventWord S w)) := by
      funext x
      by_cases h : x∈A <;> by_cases t : x∈finiteEventWord S w <;> simp [realEvent,h,t]
    rw [e]
    exact (@condExp_indicator X ℝ mid large _ _ _ μ (realEvent (finiteEventWord S w)) A
      (@integrable_realEvent X large μ _ _ (finiteEventWord_measurable gen.1 w)) (hsm _ mA)).symm
  have out : ∀ V : Set X,@MeasurableSet X mid V→∃ L : Set X,@MeasurableSet X m L ∧ V=ᵐ[μ] L :=
    @intermediate_conditional_trace X large μ _ m mid hM hm B (relativeWordPi_isPi small S)
      (relativeWordPi_univ small S) allB trace reading
  have hgen : RelativeGenerators (large:=mid) (μ.trim hm) small univ U := by
    refine ⟨hU,fun A hA _=>?_⟩
    obtain ⟨L,mL,e⟩ := out A hA
    refine ⟨L,mL,?_⟩
    have z : A=ᵐ[μ.trim hm] L := @ae_eq_events_trim X large μ mid hm A L hA (hM _ mL) e
    filter_upwards [z] with x hx
    simpa only [univ_inter] using iff_of_eq hx
  exact ((relativeMeasuredType_min (large:=mid) (μ.trim hm) small univ).2 ⟨U,hgen,rfl⟩).trans
    (Cardinal.mk_range_le.trans (finite_word_rational_cardinal_bound hinf hs))

#print axioms relative_measured_type_intermediate_le
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
