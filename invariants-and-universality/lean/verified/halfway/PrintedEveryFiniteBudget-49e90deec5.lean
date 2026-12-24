module
public import PrintedIndependentObservations
public import MomentAssignment
import all MomentAssignment
import all PackingFiniteAndAtomic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.List.OfFn
import all PrintedIndependentObservations
import all SharpRepairFrontierMaps
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public section
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget
open InvariantsUniversality.Transport.Transfer
set_option linter.style.haveILetI false

theorem graphKernel_restrict_column {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure X) [SFinite μ]
    (K : Kernel X Y) [IsMarkovKernel K] (y : Y) :
    (μ ⊗ₘ K).restrict (univ×ˢ{y}) =
      (μ.withDensity (fun x=>K x {y})).map (fun x=>(x,y)) := by
  ext1 D hD
  have hf : Measurable (fun x : X=>(x,y)) := measurable_id.prodMk measurable_const
  have hV : MeasurableSet (univ×ˢ({y} : Set Y) : Set (X×Y)) :=
    MeasurableSet.univ.prod (measurableSet_singleton y)
  rw [Measure.restrict_apply hD,Measure.compProd_apply (hD.inter hV),
    Measure.map_apply hf hD,withDensity_apply _ (hf hD),←lintegral_indicator (hf hD)]
  apply lintegral_congr
  intro x
  by_cases hx : (x,y)∈D
  · have he : Prod.mk x ⁻¹' (D∩(univ×ˢ{y}))={y} := by
      ext z
      change (x,z)∈D ∧ (x∈(univ : Set X) ∧ z=y) ↔ z=y
      exact ⟨fun h=>h.2.2,fun h=>h.symm ▸ ⟨hx,trivial,rfl⟩⟩
    rw [he,Set.indicator_of_mem (show x∈(fun t : X=>(t,y))⁻¹'D from hx)]
  · have he : Prod.mk x ⁻¹' (D∩(univ×ˢ{y}))=∅ := by
      ext z
      refine ⟨fun h=>?_,fun h=>h.elim⟩
      have hz : z=y := h.2.2
      exact hx (hz ▸ h.1)
    rw [he,measure_empty,Set.indicator_of_notMem (show x∉(fun t : X=>(t,y))⁻¹'D from hx)]

/-- The row-atom hypothesis kills every graph of nonatomic outputs, as an
actual Borel event of the conditional joining. -/
theorem graphKernel_off_atoms_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [SFinite ν] (K : Kernel X Y) [IsMarkovKernel K]
    (hRow : ∀ᵐ x ∂μ,∀ y : Y,ν {y}=0 → K x {y}=0)
    {T : X→Y} (mT : Measurable T) :
    (μ ⊗ₘ K) {z : X×Y | z.2=T z.1 ∧ ν {z.2}=0}=0 := by
  let A := {y : Y | ν {y}≠0}
  have hA : A.Countable := Set.countable_coe_iff.mp (graphMassAtom_countable ν)
  have mS : MeasurableSet {z : X×Y | z.2=T z.1 ∧ ν {z.2}=0} := by
    have hZ : {y : Y | ν {y}=0}=Aᶜ := by ext y; simp [A]
    exact (measurableSet_eq_fun measurable_snd (mT.comp measurable_fst)).inter
      (measurable_snd (hZ.symm ▸ hA.measurableSet.compl))
  rw [Measure.compProd_apply mS]
  refine (lintegral_congr_ae (g:=fun _ : X=>0) ?_).trans lintegral_zero
  filter_upwards [hRow] with x hx
  by_cases hy : ν {T x}=0
  · have hSub : Prod.mk x ⁻¹' {z : X×Y | z.2=T z.1 ∧ ν {z.2}=0} ⊆ {T x} := fun _ hz=>hz.1
    exact measure_mono_null hSub (hx _ hy)
  · have he : Prod.mk x ⁻¹' {z : X×Y | z.2=T z.1 ∧ ν {z.2}=0}=∅ := by
      ext y
      exact ⟨fun h=>hy (h.1 ▸ h.2),fun h=>h.elim⟩
    rw [he,measure_empty]

theorem graphBudgetKernelOverlap_column {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {n : ℕ} [NeZero n] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K] (T : Fin n→X→Y) (mT : ∀ j,Measurable (T j)) (y : Y) :
    ((μ ⊗ₘ K) ⊓ graphBudgetAverage μ T) (univ×ˢ{y}) =
      ∫⁻ x, min (K x {y}) (graphCountDensity T y x) ∂μ := by
  let D : Set (X×Y) := univ×ˢ{y}
  have mD : MeasurableSet D := MeasurableSet.univ.prod (measurableSet_singleton y)
  let f : X→X×Y := fun x=>(x,y)
  have hf : MeasurableEmbedding f :=
    (MeasurableEquiv.prodComm : Y×X ≃ᵐ X×Y).measurableEmbedding.comp (measurableEmbedding_prodMk_left y)
  rw [←Measure.restrict_apply_univ (s:=D),graphBudget_restrict_inf _ _ mD,
    graphKernel_restrict_column μ K y,graphBudgetAverage_restrict_column μ T mT y]
  change (((μ.withDensity (fun x=>K x {y})).map f) ⊓
    ((μ.withDensity (graphCountDensity T y)).map f)) univ=_
  rw [←graphBudget_map_inf_embedding _ _ hf,
    ←graphBudget_withDensity_inf μ (K.measurable_coe (measurableSet_singleton y))
    (graphCountDensity_measurable T mT y),Measure.map_apply hf.measurable MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]

#print axioms graphKernel_restrict_column
#print axioms graphBudgetKernelOverlap_column
end InvariantsUniversality.Transport.IndependentGraphBudget

public section
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.IndependentGraphBudget
open InvariantsUniversality.Transport.Transfer
set_option linter.style.haveILetI false

noncomputable def graphConditionalAtomOverlap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} (μ : Measure X) (K : Kernel X Y) (T : Fin n→X→Y) (y : Y) : ℝ :=
  ∫ x, min ((K x).real {y}) ((graphBudgetCount T x y:ℝ)/n) ∂μ

theorem graphBudgetKernelOverlap_total {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {n : ℕ} [NeZero n]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (K : Kernel X Y) [IsMarkovKernel K]
    (hRow : ∀ᵐ x ∂μ,∀ y : Y,ν {y}=0 → K x {y}=0)
    (T : Fin n→X→Y) (mT : ∀ j,Measurable (T j)) :
    ((μ ⊗ₘ K) ⊓ graphBudgetAverage μ T).real univ =
      ∑' y : graphMassAtom ν, graphConditionalAtomOverlap μ K T y.val := by
  classical
  let L := graphBudgetAverage μ T
  let P := μ ⊗ₘ K
  let γ := P⊓L
  change γ.real univ=_
  letI : IsProbabilityMeasure L := graphBudgetAverage_probability μ T mT
  letI : Countable (graphMassAtom ν) := graphMassAtom_countable ν
  let A := {y : Y | ν {y}≠0}
  have hA : A.Countable := Set.countable_coe_iff.mp (graphMassAtom_countable ν)
  let V : Set (X×Y) := univ×ˢA
  let G : Set (X×Y) := ⋃ j, {z : X×Y | z.2=T j z.1}
  have mG : MeasurableSet G := MeasurableSet.iUnion fun j=>
    measurableSet_eq_fun measurable_snd ((mT j).comp measurable_fst)
  have mV : MeasurableSet V := MeasurableSet.univ.prod hA.measurableSet
  have hLG : L Gᶜ=0 := by
    rw [show L=graphBudgetAverage μ T from rfl,graphBudgetAverage_apply μ T mT mG.compl]
    have he (j : Fin n) : (fun x=>(x,T j x)) ⁻¹' Gᶜ=∅ := by
      ext x
      simp only [mem_preimage,mem_compl_iff,mem_empty_iff_false,iff_false,not_not]
      exact mem_iUnion.mpr ⟨j,rfl⟩
    simp_rw [he,measure_empty,Finset.sum_const_zero,mul_zero]
  have hPG : P (G∩Vᶜ)=0 := by
    have hSub : G∩Vᶜ ⊆ ⋃ j : Fin n, {z : X×Y | z.2=T j z.1 ∧ ν {z.2}=0} := by
      rintro z ⟨hG,hV⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp hG
      refine mem_iUnion.mpr ⟨j,hj,?_⟩
      by_contra! hn
      exact hV ⟨trivial,hn⟩
    exact measure_mono_null hSub (measure_iUnion_null fun j=>
      graphKernel_off_atoms_null μ ν K hRow (mT j))
  have hγ : γ Vᶜ=0 := by
    have h₀ : γ Gᶜ=0 := (Measure.absolutelyContinuous_of_le (show γ≤L from inf_le_right)) hLG
    have h₁ : γ (G∩Vᶜ)=0 := (Measure.absolutelyContinuous_of_le (show γ≤P from inf_le_left)) hPG
    exact measure_mono_null (fun z hz=>by
      by_cases h : z∈G
      · exact Or.inl ⟨h,hz⟩
      · exact Or.inr h) (measure_union_null h₁ h₀)
  have hV : V=⋃ y : graphMassAtom ν,(univ×ˢ({y.val} : Set Y)) := by
    ext z
    simp only [V,mem_prod,mem_univ,true_and,mem_iUnion,mem_singleton_iff]
    exact ⟨fun hz=>⟨⟨z.2,hz⟩,rfl⟩,fun ⟨y,hy⟩=>hy.symm ▸ y.2⟩
  have hd : Pairwise (Disjoint on (fun y : graphMassAtom ν=>(univ×ˢ({y.val} : Set Y) : Set (X×Y)))) :=
    fun i j h=>disjoint_left.mpr (fun _ hi hj=>h (Subtype.ext (hi.2.symm.trans hj.2)))
  have hWhole : γ univ=∑' y : graphMassAtom ν,γ (univ×ˢ{y.val}) := by
    rw [←measure_add_measure_compl mV,hγ,add_zero,hV,measure_iUnion hd
      (fun _=>MeasurableSet.univ.prod (measurableSet_singleton _))]
  have hOne (y : Y) : γ.real (univ×ˢ{y}) = graphConditionalAtomOverlap μ K T y := by
    have hM : γ (univ×ˢ{y})=∫⁻ x, min (K x {y}) (graphCountDensity T y x) ∂μ :=
      graphBudgetKernelOverlap_column μ K T mT y
    rw [measureReal_def,hM]
    have hh := integral_toReal (μ:=μ)
      (((K.measurable_coe (measurableSet_singleton y)).min (graphCountDensity_measurable T mT y))).aemeasurable
      (ae_of_all _ fun x=>lt_top_iff_ne_top.mpr
        (ne_top_of_le_ne_top (measure_ne_top (K x) {y}) (min_le_left _ _)))
    exact hh.symm.trans (integral_congr_ae (ae_of_all _ fun x=>by
      change (min (K x {y}) (graphCountDensity T y x)).toReal =
        min ((K x).real {y}) ((graphBudgetCount T x y:ℝ)/n)
      rw [ENNReal.toReal_min (measure_ne_top (K x) {y}) (graphCountDensity_ne_top T y x),
        graphCountDensity_toReal]
      rfl))
  calc
    _=(∑' y : graphMassAtom ν,γ (univ×ˢ{y.val})).toReal := congrArg ENNReal.toReal hWhole
    _=∑' y : graphMassAtom ν,γ.real (univ×ˢ{y.val}) := ENNReal.tsum_toReal_eq (fun _=>measure_ne_top γ _)
    _=_ := tsum_congr (fun y=>hOne y.val)

theorem graphTV_of_actual_joining_under_row_atoms {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {n : ℕ} [NeZero n] (π : Measure (X×Y)) [IsProbabilityMeasure π]
    (hRow : ∀ᵐ x ∂π.fst,∀ y : Y,π.snd {y}=0 → stdCondKernel π x {y}=0)
    (T : Fin n→X→Y) (mT : ∀ j,Measurable (T j)) :
    graphBudgetTV π (graphBudgetAverage π.fst T) =
      1-∑' y : graphMassAtom π.snd,graphConditionalAtomOverlap π.fst (stdCondKernel π) T y.val := by
  letI : IsProbabilityMeasure (graphBudgetAverage π.fst T) :=
    graphBudgetAverage_probability π.fst T mT
  rw [graphBudgetTV_eq_one_sub_meet]
  have H : (π ⊓ graphBudgetAverage π.fst T).real univ =
      ∑' y : graphMassAtom π.snd,graphConditionalAtomOverlap π.fst (stdCondKernel π) T y.val := by
    calc
      _=((π.fst ⊗ₘ stdCondKernel π)⊓graphBudgetAverage π.fst T).real univ :=
        congrArg (fun ρ : Measure (X×Y)=>(ρ⊓graphBudgetAverage π.fst T).real univ) (conditionalStandard_compProd π)
      _=_ := graphBudgetKernelOverlap_total π.fst π.snd (stdCondKernel π) hRow T mT
  rw [H]

#print axioms graphBudgetKernelOverlap_total
#print axioms graphTV_of_actual_joining_under_row_atoms
end InvariantsUniversality.Transport.IndependentGraphBudget
public section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
open InvariantsUniversality.Transport.Transfer InvariantsUniversality.Transport.ConditionalRead
open InvariantsUniversality.Transport.IndependentGraphBudget
namespace InvariantsUniversality.Transport.CountBudget
noncomputable section
set_option linter.style.haveILetI false
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

theorem physical_finite_atomless_push (m : Measure X) [IsFiniteMeasure m] [NullSingletonClass m]
    (q : Measure Y) [IsFiniteMeasure q] (he : m univ=q univ) :
    ∃ f : X→Y, MeasurePreserving f m q := by
  classical
  by_cases hm : m=0
  · have hq : q=0 := Measure.measure_univ_eq_zero.mp (by rw [← he,hm]; simp)
    exact ⟨fun _ => Classical.choice inferInstance,measurable_const,by simp [hm,hq]⟩
  let a := m univ
  have ha0 : a≠0 := fun h => hm (Measure.measure_univ_eq_zero.mp h)
  have hat : a≠∞ := measure_ne_top m _
  let m₁ := a⁻¹ • m
  let q₁ := a⁻¹ • q
  haveI : IsProbabilityMeasure m₁ := ⟨by simp [m₁,a,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel ha0 hat]⟩
  haveI : IsProbabilityMeasure q₁ := ⟨by
    rw [show q₁ univ=a⁻¹*q univ from Measure.smul_apply _ _ _,← he,ENNReal.inv_mul_cancel ha0 hat]⟩
  haveI : NullSingletonClass m₁ := ⟨fun x => by
    simp [m₁,Measure.smul_apply,measure_singleton]⟩
  obtain ⟨U,hU,eU⟩ := exists_uniform_read m₁
  obtain ⟨Q,hQ,eQ⟩ := exists_uniform_sample q₁
  have hM : MeasurePreserving (Q ∘ U) m₁ q₁ :=
    (⟨hQ,eQ⟩ : MeasurePreserving Q _ _).comp ⟨hU,eU⟩
  refine ⟨Q ∘ U,hM.measurable,?_⟩
  have e := congrArg (fun k : Measure Y => a • k) hM.map_eq
  dsimp only [m₁,q₁] at e
  rw [Measure.map_smul] at e <;> try exact hM.measurable.aemeasurable
  simpa only [smul_smul,ENNReal.mul_inv_cancel ha0 hat,one_smul] using e

theorem graph_label_physical_fill (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (L : X→Option (graphMassAtom ν))
    (hL : ∀ a, MeasurableSet {x | L x=a})
    (hm : ∀ a : graphMassAtom ν, μ {x | L x=some a}=ν {a.val})
    (hs : μ {x | L x=none}=ν {y | ν {y}≠0}ᶜ) :
    ∃ T : X→Y, MeasurePreserving T μ ν ∧
      (∀ a : graphMassAtom ν, {x | T x=a.val} =ᵐ[μ] {x | L x=some a}) := by
  classical
  letI : Countable (graphMassAtom ν) := graphMassAtom_countable ν
  let A : Set Y := {y | ν {y}≠0}
  let mA : MeasurableSet A := (Set.countable_coe_iff.mp (graphMassAtom_countable ν)).measurableSet
  let B := fun a : Option (graphMassAtom ν) => {x | L x=a}
  let S := B none
  have mS : MeasurableSet S := hL none
  haveI : NullSingletonClass (μ.restrict S) := ⟨fun x => le_antisymm ((Measure.restrict_le_self (μ := μ) (s := S) {x}).trans_eq (measure_singleton x)) bot_le⟩
  obtain ⟨Q,hQ⟩ := physical_finite_atomless_push (μ.restrict S) (ν.restrict Aᶜ)
    (by simpa only [Measure.restrict_apply_univ] using hs)
  let fill : Option (graphMassAtom ν)→Y := fun a => a.elim (Classical.choice inferInstance) Subtype.val
  let T := S.piecewise Q (fill ∘ L)
  have hmeas : Measurable (fill ∘ L) := by
    intro E hE
    have he : (fill ∘ L) ⁻¹' E = ⋃ (a : Option (graphMassAtom ν)) (_ : fill a ∈ E), B a := by
      ext x
      simp only [mem_preimage,Function.comp_apply,mem_iUnion]
      exact ⟨fun hx => ⟨L x,hx,rfl⟩,fun ⟨a,ha,hx⟩ => by
        change L x=a at hx
        rw [hx]
        exact ha⟩
    rw [he]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => hL a
  have mT : Measurable T := hQ.measurable.ite mS hmeas
  have hpart : T =ᵐ[μ.restrict S] Q :=
    (ae_restrict_mem mS).mono (fun x hx => by simp [T,hx])
  have hother : ((μ.restrict Sᶜ).map T) = ν.restrict A := by
    let D (a : graphMassAtom ν) := B (some a)
    have hD : (⋃ a, D a)=Sᶜ := by
      ext x
      cases hx : L x <;> simp [D,S,B,hx]
    have hdis : Pairwise (Disjoint on D) :=
      fun a b hab => disjoint_left.mpr fun x hx hy => hab (Option.some.inj (hx.symm.trans hy))
    rw [← hD,Measure.restrict_iUnion hdis (fun a => hL (some a)),Measure.map_sum mT.aemeasurable]
    have hA : (⋃ a : graphMassAtom ν, ({a.val} : Set Y))=A := by
      ext y
      simp only [mem_iUnion,mem_singleton_iff]
      exact ⟨fun ⟨z,hz⟩ => hz ▸ z.2,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
    rw [← hA,Measure.restrict_iUnion
      (fun a b hab => disjoint_singleton.mpr (fun e => hab (Subtype.ext e)))
      (fun _ => measurableSet_singleton _)]
    congr 1
    funext a
    have he : T =ᵐ[μ.restrict (D a)] (fun _ => a.val) := by
      apply (ae_restrict_mem (hL (some a))).mono
      intro x hx
      change L x=some a at hx
      have hN : x∉S := by simp [S,B,hx]
      simp [T,hN,fill,hx]
    rw [Measure.map_congr he,Measure.map_const,Measure.restrict_singleton,Measure.restrict_apply_univ]
    exact congrArg (fun v : ℝ≥0∞ => v • Measure.dirac a.val) (hm a)
  refine ⟨T,⟨mT,?_⟩,fun a => ?_⟩
  · calc
      μ.map T = ((μ.restrict S)+(μ.restrict Sᶜ)).map T :=
        congrArg (Measure.map T) (Measure.restrict_add_restrict_compl (μ := μ) mS).symm
      _ = ν := by
        rw [Measure.map_add _ _ mT,Measure.map_congr hpart,hQ.map_eq,hother,add_comm,
          Measure.restrict_add_restrict_compl mA]
  have hzero : ∀ᵐ x ∂μ.restrict S,T x≠a.val := by
    rw [← ae_map_iff (p := fun y => y≠a.val) mT.aemeasurable (measurableSet_singleton a.val).compl,
      Measure.map_congr hpart,hQ.map_eq]
    refine ae_iff.mpr ?_
    change (ν.restrict Aᶜ) {y | ¬ y≠a.val}=0
    rw [show {y : Y | ¬ y≠a.val}={a.val} by ext; simp,Measure.restrict_apply (measurableSet_singleton _)]
    have he : ({a.val} : Set Y)∩Aᶜ=∅ := by
      ext y
      constructor
      · rintro ⟨rfl,h⟩
        exact (h a.2).elim
      · exact False.elim
    rw [he,measure_empty]
  change ∀ᵐ x ∂μ, (T x=a.val)=(L x=some a)
  rw [← Measure.restrict_add_restrict_compl (μ := μ) mS,ae_add_measure_iff]
  constructor
  · filter_upwards [ae_restrict_mem mS,hzero] with x hx hZ
    apply propext
    change L x=none at hx
    simp [hx,hZ]
  · filter_upwards [ae_restrict_mem mS.compl] with x hx
    have hn : L x ≠ none := hx
    cases h : L x with
    | none => exact (hn h).elim
    | some a' =>
      apply propext
      have hs' : x∉S := hx
      simpa [T,hs',Function.comp_apply,h,fill] using
        (Subtype.val_inj : (a'.val=a.val) ↔ a'=a)


#print axioms physical_finite_atomless_push
#print axioms graph_label_physical_fill
theorem physical_null_singletons_event_atomless (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    InvariantsAndUniversality.MeasureGeometry.EventAtomlessOn μ (univ : Set X) := by
  intro A _ hA hPos
  let m := μ.restrict A
  let q := (μ A) • uniformReal
  haveI : NullSingletonClass m := ⟨fun x => le_antisymm
    ((Measure.restrict_le_self (μ:=μ) (s:=A) {x}).trans_eq (measure_singleton x)) bot_le⟩
  haveI : IsFiniteMeasure q := ⟨by simp [q,Measure.smul_apply,smul_eq_mul,measure_lt_top]⟩
  have hMass : m univ=q univ := by simp [m,q,Measure.smul_apply,smul_eq_mul]
  obtain ⟨f,hf⟩ := physical_finite_atomless_push m q hMass
  let E := f ⁻¹' Iic (1/2 : ℝ)
  have mE : MeasurableSet E := hf.measurable measurableSet_Iic
  have h1 : m E = μ A * ENNReal.ofReal (1/2 : ℝ) := by
    rw [← Measure.map_apply hf.measurable measurableSet_Iic,hf.map_eq]
    simp only [q,Measure.smul_apply,smul_eq_mul,
      uniformReal_Iic (1/2) (by norm_num) (by norm_num)]
  have h2 : m Eᶜ = μ A * ENNReal.ofReal (1/2 : ℝ) := by
    rw [← show f ⁻¹' (Iic (1/2 : ℝ))ᶜ=Eᶜ from rfl,
      ← Measure.map_apply hf.measurable measurableSet_Iic.compl,hf.map_eq]
    simp only [q,Measure.smul_apply,smul_eq_mul]
    congr 1
    rw [prob_compl_eq_one_sub measurableSet_Iic,uniformReal_Iic (1/2) (by norm_num) (by norm_num),
      ← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ)≤1/2)]
    norm_num
  refine ⟨E∩A,inter_subset_right,mE.inter hA,?_ ,?_⟩
  · rw [← Measure.restrict_apply mE, h1]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hPos.ne' (by norm_num))
  · rw [show (A \ (E∩A)) = Eᶜ∩A by ext x; simp; tauto,← Measure.restrict_apply mE.compl,h2]
    exact pos_iff_ne_zero.mpr (mul_ne_zero hPos.ne' (by norm_num))

#print axioms physical_null_singletons_event_atomless

end
end InvariantsUniversality.Transport.CountBudget
public section
open Set Filter Function MeasureTheory Topology
open InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.CountBudget
noncomputable section
variable {X J : Type*} [MeasurableSpace X] [DecidableEq J]
set_option linter.unusedSectionVars false

abbrev CountVector (J : Type*) (n : ℕ) := {k : J →₀ ℕ // k.sum (fun _ => id)=n}

def tupleCount {n : ℕ} (t : Fin n→J) : CountVector J n :=
  ⟨Multiset.toFinsupp ((List.ofFn t : List J) : Multiset J), by
    rw [← Finsupp.card_toMultiset,Multiset.toFinsupp_toMultiset]
    simp⟩

theorem tupleCount_apply {n : ℕ} (t : Fin n→J) (j : J) :
    (tupleCount t).val j = ∑ i : Fin n, if t i=j then 1 else 0 := by
  change Multiset.toFinsupp ((List.ofFn t : List J) : Multiset J) j=_
  rw [Multiset.toFinsupp_apply]
  rw [Multiset.coe_count]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih (fun i => t i.succ)]
    by_cases h : t 0=j <;> simp [h,add_comm]

theorem tupleCount_surjective (n : ℕ) :
    Surjective (tupleCount (J:=J) (n:=n)) := by
  intro k
  obtain ⟨l,hl⟩ := Quot.exists_rep k.val.toMultiset
  have hL : l.length=n := by
    have h := congrArg Multiset.card hl
    change l.length=(k.val.toMultiset).card at h
    rwa [Finsupp.card_toMultiset,k.2] at h
  let t := fun i : Fin n => l.get (Fin.cast hL.symm i)
  have he : List.ofFn t = l := by
    subst n
    exact List.ofFn_get l
  refine ⟨t,Subtype.ext ?_⟩
  change Multiset.toFinsupp (↑(List.ofFn t))=k.val
  rw [he, show ((l : List J) : Multiset J)=k.val.toMultiset from hl,Finsupp.toMultiset_toFinsupp]

def realizeCount {n : ℕ} (k : CountVector J n) : Fin n → J :=
  (tupleCount_surjective n k).choose

theorem realizeCount_spec {n : ℕ} (k : CountVector J n) : tupleCount (realizeCount k)=k :=
  (tupleCount_surjective n k).choose_spec

instance instNonemptyCountVector [Nonempty J] (n : ℕ) : Nonempty (CountVector J n) :=
  ⟨tupleCount (fun _ => Classical.choice inferInstance)⟩

instance instCountableCountVector [Countable J] (n : ℕ) : Countable (CountVector J n) :=
  (tupleCount_surjective (J:=J) n).countable

theorem tupleCount_rotate {n : ℕ} [NeZero n] (t : Fin n→J) (r : Fin n) :
    tupleCount (fun i => t (r+i)) = tupleCount t := by
  apply Subtype.ext
  ext j
  simp only [tupleCount_apply]
  exact Fintype.sum_equiv (Equiv.addLeft r) _ _ (fun _ => rfl)

theorem tupleCount_average {n : ℕ} [NeZero n] (t : Fin n→J) (s : Fin n) (j : J) :
    (∑ r : Fin n, if t (r+s)=j then (1:ℝ≥0∞) else 0) = ((tupleCount t).val j : ℝ≥0∞) := by
  rw [tupleCount_apply,Nat.cast_sum]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun i => ?_)
  have hR : (Equiv.addRight s) i=i+s := rfl
  rw [hR]
  by_cases h : t (i+s)=j <;> simp [h]

def groupRows {I V : Type*} (c : I→V) (r : I→Measure X) (j : V) : Measure X :=
  Measure.sum (fun i : c ⁻¹' {j} => r i)

theorem sum_groupRows {I V : Type*} (c : I→V) (r : I→Measure X) :
    Measure.sum (groupRows c r)=Measure.sum r := by
  ext1 S hS
  simp only [groupRows,Measure.sum_apply _ hS]
  exact ENNReal.tsum_fiberwise (fun i => r i S) c

theorem groupRows_moment {I V : Type*} (c : I→V) (r : I→Measure X)
    (w : V→X→ℝ≥0∞) (_hw : ∀ j, Measurable (w j)) :
    (∑' j, ∫⁻ x, w j x ∂(groupRows c r j)) = ∑' i, ∫⁻ x, w (c i) x ∂(r i) := by
  simp only [groupRows]
  simp_rw [lintegral_sum_measure]
  rw [← ENNReal.tsum_fiberwise _ c]
  congr with j
  congr with i
  have he : c i.1=j := i.2
  rw [he]

theorem groupRows_weighted_mass {I V : Type*} (c : I→V) (r : I→Measure X)
    (w : V→ℝ≥0∞) :
    (∑' j, w j * (groupRows c r j) univ) = ∑' i, w (c i) * r i univ := by
  simp only [groupRows,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_fiberwise _ c]
  congr with j
  congr with i
  have he : c i.1=j := i.2
  rw [he]

#print axioms tupleCount_surjective
#print axioms tupleCount_average
#print axioms groupRows_moment
variable [Nonempty J] {n : ℕ} [NeZero n] [Encodable (Fin n→J)]

def slotCode (n : ℕ) (J : Type*) [Encodable (Fin n→J)] [Nonempty J] (i : ℕ) : Fin n→J :=
    (Encodable.decode₂ (Fin n→J) i).getD (fun _ => Classical.choice inferInstance)

def slotActive (n : ℕ) (J : Type*) [Encodable (Fin n→J)] : Set ℕ :=
    range (Encodable.encode : (Fin n→J)→ℕ)

theorem slotCode_listing (t : Fin n→J) : slotCode n J (Encodable.encode t)=t := by
  simp [slotCode,Encodable.decode₂_encode]

theorem slotCode_injOn : InjOn (slotCode n J) (slotActive n J) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
  simpa only [slotCode_listing] using congrArg Encodable.encode h

def countBudgetRows (μ : Measure X) (v : J→ℝ≥0∞) (R : CountVector J n→Measure X) : Prop :=
    Measure.sum R=μ ∧
      ∀ j, (∑' k, ((k.val j : ℝ≥0∞)/(n:ℝ≥0∞)) * R k univ)=v j

def countsToSlots (R : CountVector J n→Measure X) : ℕ → Measure X :=
    groupRows (fun (b : CountVector J n × Fin n) =>
      Encodable.encode (fun i : Fin n => realizeCount b.1 (b.2+i)))
      (fun b => (n:ℝ≥0∞)⁻¹ • R b.1)

theorem countsToSlots_sum (R : CountVector J n→Measure X) :
    Measure.sum (countsToSlots R)=Measure.sum R := by
  unfold countsToSlots
  rw [sum_groupRows]
  ext1 S hS
  simp only [Measure.sum_apply _ hS,Measure.smul_apply,smul_eq_mul]
  rw [ENNReal.tsum_prod (f := fun k (_ : Fin n) => (n:ℝ≥0∞)⁻¹ * R k S)]
  simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top _),one_mul]

theorem countsToSlots_slot (R : CountVector J n→Measure X) (s : Fin n) (j : J) :
    (∑' i, if slotCode n J i s=j then countsToSlots R i univ else 0) =
      ∑' k, ((k.val j : ℝ≥0∞)/(n:ℝ≥0∞)) * R k univ := by
  classical
  have he : (∑' i, if slotCode n J i s=j then countsToSlots R i univ else 0) =
      ∑' i, (if slotCode n J i s=j then (1:ℝ≥0∞) else 0) * countsToSlots R i univ := by
    apply tsum_congr
    intro i
    by_cases h : slotCode n J i s=j <;> simp [h]
  rw [he]
  unfold countsToSlots
  rw [groupRows_weighted_mass]
  rw [ENNReal.tsum_prod (f := fun k r =>
    (if slotCode n J (Encodable.encode (fun i : Fin n => realizeCount k (r+i))) s=j
      then (1:ℝ≥0∞) else 0) * ((n:ℝ≥0∞)⁻¹ • R k) univ)]
  apply tsum_congr
  intro k
  simp only [slotCode_listing,Measure.smul_apply,smul_eq_mul,tsum_fintype,← Finset.sum_mul]
  rw [tupleCount_average,realizeCount_spec,div_eq_mul_inv,mul_assoc]

theorem countsToSlots_active (R : CountVector J n→Measure X) (i : ℕ) (hi : i∉slotActive n J) :
    countsToSlots R i univ=0 := by
  unfold countsToSlots groupRows
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hEmpty : IsEmpty ↑((fun b : CountVector J n × Fin n =>
      Encodable.encode (fun j : Fin n => realizeCount b.1 (b.2+j))) ⁻¹' {i}) :=
    ⟨fun b => hi ⟨_,b.2⟩⟩
  exact tsum_empty

theorem countsToSlots_moment (R : CountVector J n→Measure X)
    (w : CountVector J n→X→ℝ≥0∞) (hw : ∀ i, Measurable (w i)) :
    (∑' i, ∫⁻ x, w (tupleCount (slotCode n J i)) x ∂(countsToSlots R i)) =
      ∑' k, ∫⁻ x, w k x ∂(R k) := by
  unfold countsToSlots
  rw [groupRows_moment _ _ _ (fun _ => hw _)]
  rw [ENNReal.tsum_prod (f := fun k r =>
    ∫⁻ x, w (tupleCount (slotCode n J (Encodable.encode
      (fun i : Fin n => realizeCount k (r+i))))) x ∂((n:ℝ≥0∞)⁻¹ • R k))]
  apply tsum_congr
  intro k
  simp only [slotCode_listing,tupleCount_rotate,realizeCount_spec,lintegral_smul_measure,smul_eq_mul,
    tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top _),one_mul]

def slotsToCounts (r : ℕ→Measure X) : CountVector J n→Measure X :=
    groupRows (fun i => tupleCount (slotCode n J i)) r

theorem slotsToCounts_sum (r : ℕ→Measure X) : Measure.sum (slotsToCounts (J:=J) (n:=n) r)=Measure.sum r :=
    sum_groupRows _ _

theorem slotsToCounts_moment (r : ℕ→Measure X) (w : CountVector J n → X→ℝ≥0∞)
    (hw : ∀ i, Measurable (w i)) :
    (∑' k, ∫⁻ x, w k x ∂(slotsToCounts r k)) =
      ∑' i, ∫⁻ x, w (tupleCount (slotCode n J i)) x ∂(r i) :=
    groupRows_moment _ _ _ hw

theorem slotsToCounts_budget (r : ℕ→Measure X) (v : J→ℝ≥0∞)
    (hr : ∀ (s : Fin n) j, (∑' i, if slotCode n J i s=j then r i univ else 0)=v j) (j : J) :
    (∑' k, ((k.val j:ℝ≥0∞)/(n:ℝ≥0∞)) * slotsToCounts (J:=J) (n:=n) r k univ)=v j := by
  classical
  unfold slotsToCounts
  rw [groupRows_weighted_mass]
  have he (i : ℕ) : ((((tupleCount (slotCode n J i)).val j:ℕ):ℝ≥0∞)/(n:ℝ≥0∞)) * r i univ =
      (n:ℝ≥0∞)⁻¹ * ∑ s : Fin n, if slotCode n J i s=j then r i univ else 0 := by
    rw [tupleCount_apply,Nat.cast_sum,div_eq_mul_inv,mul_comm _ ((n:ℝ≥0∞)⁻¹),mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : slotCode n J i k=j <;> simp [h]
  rw [tsum_congr he,ENNReal.tsum_mul_left,
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  simp only [hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top _),one_mul]

#print axioms countsToSlots_slot
#print axioms countsToSlots_moment
#print axioms slotsToCounts_budget

section RNPart
variable {I : Type*} [Countable I] [Nonempty I] (μ : Measure X) [IsFiniteMeasure μ]

theorem finite_random_rows_from_actual_density (p : I→X→ℝ≥0∞) (hp : ∀ i, Measurable (p i))
    (hS : ∀ x, (∑' i, p i x)=1) :
    Measure.sum (fun i => μ.withDensity (p i))=μ := by
  rw [← withDensity_tsum hp,show (∑' i, p i) = 1 from funext (fun x => (ENNReal.tsum_apply.trans (hS x))),
    withDensity_one]

theorem finite_random_rows_exact_density (r : I→Measure X) (hr : Measure.sum r=μ) :
    ∃ p : I→X→ℝ≥0∞, (∀ i, Measurable (p i)) ∧ (∀ x, (∑' i, p i x)=1) ∧
      ∀ i, μ.withDensity (p i)=r i := by
  classical
  have hle (i : I) : r i≤μ := (Measure.le_sum r i).trans_eq hr
  have _ (i : I) : IsFiniteMeasure (r i) := isFiniteMeasure_of_le _ (hle i)
  let d := fun i => (r i).rnDeriv μ
  have hd : ∀ i, Measurable (d i) := fun i => Measure.measurable_rnDeriv _ _
  have he (i : I) : μ.withDensity (d i)=r i := Measure.withDensity_rnDeriv_eq _ _
    (Measure.absolutelyContinuous_of_le (hle i))
  have hA : μ.withDensity (∑' i, d i)=μ.withDensity 1 := by
    rw [withDensity_tsum hd,withDensity_one]
    simpa only [he] using hr
  have hE : (∑' i, d i)=ᵐ[μ] 1 :=
    (withDensity_eq_iff_of_sigmaFinite
      (by rw [show (∑' i, d i)=(fun x => ∑' i, d i x) from funext (fun _ => ENNReal.tsum_apply)]
          exact (Measurable.tsum hd).aemeasurable)
      measurable_const.aemeasurable).mp hA
  let G := {x | (∑' i, d i x)=1}
  have hG : MeasurableSet G := measurableSet_eq_fun (Measurable.tsum hd) measurable_const
  have haG : ∀ᵐ x ∂μ, x∈G := hE.mono (fun x hx => ENNReal.tsum_apply.symm.trans hx)
  let i₀ : I := Classical.choice ‹Nonempty I›
  let p : I→X→ℝ≥0∞ := fun i => G.piecewise (d i) (fun _ => if i=i₀ then 1 else 0)
  refine ⟨p,fun i => (hd i).ite hG measurable_const,fun x => ?_,fun i => ?_⟩
  · by_cases hx : x∈G
    · simpa [p,Set.piecewise,hx] using (show (∑' i, d i x)=1 from hx)
    · simp [p,hx]
  · rw [withDensity_congr_ae (show p i =ᵐ[μ] d i from haG.mono fun x hx => by simp [p,hx]),he]

theorem finite_random_rows_weighted (p : I→X→ℝ≥0∞) (hp : ∀ i, Measurable (p i))
    (w : I→X→ℝ≥0∞) (hw : ∀ i, Measurable (w i)) :
    (∑' i, ∫⁻ x, w i x ∂(μ.withDensity (p i))) = ∫⁻ x, ∑' i, p i x*w i x ∂μ := by
  simp_rw [lintegral_withDensity_eq_lintegral_mul _ (hp _) (hw _)]
  exact (lintegral_tsum (fun i => ((hp i).mul (hw i)).aemeasurable)).symm

#print axioms finite_random_rows_exact_density
#print axioms finite_random_rows_weighted

end RNPart
section CompactPart
variable {X J : Type*} [MeasurableSpace X] [DecidableEq J]
set_option linter.unusedSectionVars false
variable {n : ℕ} (hn : 0<n)
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (slot : ℕ → Fin n → J) (v : J → ℝ≥0∞)
variable (hv : ∑' j, v j=1)

def capBody : Set (ℕ → DominatedRawRow μ) :=
  {r | Measure.sum (fun i => (r i).law μ) ≤ μ ∧
    ∀ (s : Fin n) (j : J), (∑' i, if slot i s = j then (r i).law μ univ else 0) ≤ v j}

theorem capBody_closed : IsClosed (capBody μ slot v) := by
  classical
  let R := fun (r : ℕ → DominatedRawRow μ) i => (r i).law μ
  have h1 : IsClosed {r | Measure.sum (R r) ≤ μ} := by
    have he : {r | Measure.sum (R r) ≤ μ} =
        ⋂ (F : Finset ℕ) (B : OriginalMeasureEvent X), {r | (∑ i ∈ F, R r i B.1) ≤ μ B.1} := by
      ext r
      simp only [mem_ofPred_eq,mem_iInter,Measure.le_iff]
      have hB (B : Set X) (hB : MeasurableSet B) :
          Measure.sum (R r) B ≤ μ B ↔ ∀ F : Finset ℕ, (∑ i∈F, R r i B) ≤ μ B := by
        rw [Measure.sum_apply _ hB,ENNReal.tsum_eq_iSup_sum,iSup_le_iff]
      exact ⟨fun h F B => (hB B.1 B.2).1 (h B.1 B.2) F,
        fun h B hb => (hB B hb).2 (fun F => h F ⟨B,hb⟩)⟩
    rw [he]
    exact isClosed_iInter fun F => isClosed_iInter fun B => isClosed_le
      (continuous_finsetSum F fun i _ => (DominatedRawRow.continuous_event μ ⟨B.1,B.2⟩).comp (continuous_apply i))
      continuous_const
  have h2 : IsClosed {r | ∀ (s : Fin n) (j : J),
      (∑' i, if slot i s=j then R r i univ else 0) ≤ v j} := by
    have he : {r | ∀ (s : Fin n) (j : J), (∑' i, if slot i s=j then R r i univ else 0) ≤ v j} =
        ⋂ (s : Fin n) (j : J) (F : Finset ℕ),
          {r | (∑ i ∈ F, if slot i s=j then R r i univ else 0) ≤ v j} := by
      ext r
      simp only [mem_ofPred_eq,mem_iInter,ENNReal.tsum_eq_iSup_sum,iSup_le_iff]
    rw [he]
    refine isClosed_iInter fun s => isClosed_iInter fun j => isClosed_iInter fun F =>
      isClosed_le (continuous_finsetSum F fun i _ => ?_) continuous_const
    by_cases h : slot i s=j
    · simpa only [h,ite_true,R,Function.comp_def] using (DominatedRawRow.continuous_event μ ⟨univ,MeasurableSet.univ⟩).comp
        (continuous_apply i)
    · simpa only [h,ite_false] using (continuous_const : Continuous fun _ : ℕ → DominatedRawRow μ => (0 : ℝ≥0∞))
  exact h1.inter h2

theorem capBody_mass (r : ℕ → DominatedRawRow μ) (hr : r∈capBody μ slot v) :
    (∑' i, (r i).law μ univ) ≤ 1 := by
  rw [← Measure.sum_apply _ MeasurableSet.univ,← measure_univ (μ:=μ)]
  exact hr.1 univ

theorem capBody_tail_slot (r : ℕ → DominatedRawRow μ) (hr : r∈capBody μ slot v)
    (F : Finset J) (s : Fin n) :
    (∑' i, if slot i s ∈ F then 0 else (r i).law μ univ) ≤
      ∑' j, if j ∈ F then 0 else v j := by
  classical
  let m := fun i => (r i).law μ univ
  have he (i : ℕ) : (if slot i s ∈ F then 0 else m i) =
      ∑' j, if j ∈ F then 0 else if slot i s=j then m i else 0 := by
    rw [tsum_eq_single (slot i s)]
    · simp
    · intro b hb
      by_cases hbF : b∈F
      · simp [hbF]
      · simp [hbF,Ne.symm hb]
  have he' (j : J) : (∑' i, if j∈F then 0 else if slot i s=j then m i else 0) ≤
      if j∈F then 0 else v j := by
    by_cases hj : j∈F
    · simp [hj]
    · simpa [hj,m] using hr.2 s j
  change (∑' i, if slot i s ∈ F then 0 else m i) ≤ _
  rw [tsum_congr he,ENNReal.tsum_comm]
  exact ENNReal.tsum_le_tsum he'

#print axioms capBody_closed
#print axioms capBody_tail_slot

variable (active : Set ℕ)

def activeCapBody : Set (ℕ → DominatedRawRow μ) :=
  capBody μ slot v ∩ {r | ∀ i, i∉active → (r i).law μ univ = 0}

theorem activeCapBody_closed : IsClosed (activeCapBody μ slot v active) := by
  refine (capBody_closed μ slot v).inter ?_
  rw [show {r : ℕ → DominatedRawRow μ | ∀ i, i∉active → (r i).law μ univ=0} =
     ⋂ (i : ℕ) (_ : i∉active), {r | (r i).law μ univ=0} by ext r; simp]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq
    ((DominatedRawRow.continuous_event μ ⟨univ,MeasurableSet.univ⟩).comp (continuous_apply i))
    continuous_const

theorem activeCapBody_panel (ha : InjOn slot active) (F : Finset J) :
    ∃ H : Finset ℕ, ∀ r ∈ activeCapBody μ slot v active,
      (∑' i : {i // i∉H}, (r i).law μ univ) ≤
        (n : ℝ≥0∞) * ∑' j : {j // j∉F}, v j := by
  classical
  let S := {i | i ∈ active ∧ ∀ s : Fin n, slot i s ∈ F}
  have hFin : S.Finite := by
    apply Set.Finite.of_finite_image _ (ha.mono (fun _ h => h.1))
    exact (Set.Finite.pi' (t := fun _ : Fin n => (F : Set J)) fun _ => F.finite_toSet).subset
      (fun z ⟨i,hi,hiz⟩ => show ∀ s, z s∈F from hiz ▸ hi.2)
  let H := hFin.toFinset
  refine ⟨H,fun r hr => ?_⟩
  let m := fun i => (r i).law μ univ
  have hle (i : ℕ) : (if i∈H then 0 else m i) ≤
      ∑ s : Fin n, if slot i s ∈ F then 0 else m i := by
    by_cases hiH : i∈H
    · simp [hiH]
    by_cases hi : i∈active
    · have hf : ¬ ∀ s : Fin n, slot i s∈F := by
        intro h
        exact hiH (hFin.mem_toFinset.mpr ⟨hi,h⟩)
      push Not at hf
      obtain ⟨s,hs⟩ := hf
      simpa [hiH,hs] using
        (Finset.single_le_sum (f := fun k : Fin n => if slot i k∈F then 0 else m i)
          (fun _ _ => bot_le) (Finset.mem_univ s))
    · simp [hiH,m,hr.2 i hi]
  change (∑' i : ↑((H : Set ℕ)ᶜ), m i) ≤ _
  rw [tsum_subtype ((H : Set ℕ)ᶜ) m]
  change (∑' i, (↑H : Set ℕ)ᶜ.indicator m i) ≤ _
  simp only [Set.indicator,Set.mem_compl_iff,Finset.mem_coe,ite_not]
  calc
    _ ≤ ∑' i, ∑ s : Fin n, if slot i s ∈ F then 0 else m i := ENNReal.tsum_le_tsum hle
    _ = ∑ s : Fin n, ∑' i, if slot i s ∈ F then 0 else m i := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ _s : Fin n, ∑' j : {j // j∉F}, v j := by
      refine Finset.sum_le_sum fun s _ => ?_
      change _ ≤ ∑' j : ↑((F : Set J)ᶜ), v j
      rw [tsum_subtype ((F : Set J)ᶜ) v]
      change _ ≤ ∑' j, (↑F : Set J)ᶜ.indicator v j
      simp only [Set.indicator,Set.mem_compl_iff,Finset.mem_coe,ite_not]
      exact capBody_tail_slot μ slot v r hr.1 F s
    _ = _ := by simp [nsmul_eq_mul]

#print axioms activeCapBody_panel
include hv in
theorem activeCapBody_uniform_tail (ha : InjOn slot active) {ε : ℝ≥0∞} (he : 0<ε) :
    ∃ H : Finset ℕ, ∀ r ∈ activeCapBody μ slot v active,
      (∑' i : {i // i∉H}, (r i).law μ univ) < ε := by
  have hlim := ENNReal.tendsto_tsum_compl_atTop_zero (f := v) (hv.trans_ne ENNReal.one_ne_top)
  have hmt := (ENNReal.continuous_mul_const (a := (n:ℝ≥0∞)) (by simp)).continuousAt.tendsto
      |>.comp hlim
  rw [zero_mul] at hmt
  obtain ⟨F,hF⟩ := (hmt.eventually_lt_const he).exists
  have hF' : (n:ℝ≥0∞) * (∑' j : {j // j∉F}, v j) < ε := by simpa [mul_comm] using hF
  obtain ⟨H,hH⟩ := activeCapBody_panel μ slot v active ha F
  exact ⟨H,fun r hr => (hH r hr).trans_lt hF'⟩

theorem countRowScore_continuousOn (ha : InjOn slot active)
    (w : ℕ→X→ℝ≥0∞) (hw : ∀ i, Measurable (w i)) (hwB : ∀ i x, w i x≤1)
    (hv : ∑' j, v j=1) :
    ContinuousOn (fun r : ℕ→DominatedRawRow μ => ∑' i, rowMomentRead (w i) ((r i).law μ))
      (activeCapBody μ slot v active) := by
  let b := activeCapBody μ slot v active
  let q := fun (r : ℕ→DominatedRawRow μ) i => ∫⁻ x, w i x ∂((r i).law μ)
  let err := fun (F : Finset ℕ) (r : ℕ→DominatedRawRow μ) => ∑ i∈F, (q r i).toReal
  have hle (r : ℕ→DominatedRawRow μ) (i : ℕ) : q r i ≤ (r i).law μ univ := by
    simpa [q] using (lintegral_mono (μ := (r i).law μ) (hwB i))
  have hfin (r : ℕ→DominatedRawRow μ) (i : ℕ) : q r i ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top _ _) (hle r i)
  have he : TendstoUniformlyOn err (fun r => ∑' i, rowMomentRead (w i) ((r i).law μ)) atTop b := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨H,hH⟩ := activeCapBody_uniform_tail μ slot v hv active ha (ENNReal.ofReal_pos.mpr hε)
    filter_upwards [eventually_ge_atTop H] with F hF r hr
    have ht : (∑' i, q r i) ≤ 1 :=
      (ENNReal.tsum_le_tsum (hle r)).trans (capBody_mass μ slot v r hr.1)
    have hc : (∑' i : ↑((F : Set ℕ)ᶜ), q r i) < ENNReal.ofReal ε := by
      have hf : (∑' i : ↑((F : Set ℕ)ᶜ), q r i) ≤ ∑' i : ↑((H : Set ℕ)ᶜ), (r i).law μ univ := by
        let e : (↑((F : Set ℕ)ᶜ) : Type) → ↑((H : Set ℕ)ᶜ) :=
          fun i => ⟨i,fun hi => i.2 (hF hi)⟩
        exact ENNReal.summable.tsum_le_tsum_of_inj
          (f := fun i : ↑((F : Set ℕ)ᶜ) => q r i)
          (g := fun i : ↑((H : Set ℕ)ᶜ) => (r i).law μ univ) e
          (fun _ _ he => Subtype.ext (congrArg (fun x : ↑((H : Set ℕ)ᶜ) => x.1) he))
          (fun _ _ => bot_le) (fun i => hle r i) ENNReal.summable
      exact hf.trans_lt (hH r hr)
    have ht' : (∑ i∈F, q r i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.sum_le_tsum F).trans ht)
    have hc' : (∑' i : ↑((F : Set ℕ)ᶜ), q r i) ≠ ∞ := hc.ne_top
    change dist (∑' i, (q r i).toReal) (err F r) < ε
    rw [← ENNReal.tsum_toReal_eq (hfin r),← ENNReal.sum_add_tsum_compl F,ENNReal.toReal_add ht' hc',
      ENNReal.toReal_sum (fun i _ => hfin r i)]
    rw [Real.dist_eq]
    change |err F r + (∑' i : ↑((F : Set ℕ)ᶜ), q r i).toReal - err F r| < ε
    rw [add_sub_cancel_left,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_lt_toReal hc' ENNReal.ofReal_ne_top).mpr hc |>.trans_eq
      (ENNReal.toReal_ofReal hε.le)
  refine he.continuousOn (Eventually.of_forall (fun F => ?_)).frequently
  exact (continuous_finsetSum F fun i _ => (DominatedRawRow.continuous_integral_nonnegative μ
    (w i) (hw i) (hwB i)).comp (continuous_apply i)).continuousOn

def completedBody : Set (ℕ → DominatedRawRow μ) :=
    {r ∈ activeCapBody μ slot v active | Measure.sum (fun i => (r i).law μ)=μ}

include hv in
theorem completedBody_compact (ha : InjOn slot active) :
    IsCompact (completedBody μ slot v active) := by
  let b := activeCapBody μ slot v active
  have hb : IsClosed b := activeCapBody_closed μ slot v active
  let f := fun r : ℕ→DominatedRawRow μ => ∑' i, rowMomentRead (fun _ : X => 1) ((r i).law μ)
  have hf : ContinuousOn f b := countRowScore_continuousOn μ slot v active ha
    (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => le_rfl) hv
  have he (r : ℕ→DominatedRawRow μ) (hr : r∈b) :
      f r = (Measure.sum (fun i => (r i).law μ)).real univ := by
    unfold f rowMomentRead
    rw [MeasureTheory.measureReal_def,Measure.sum_apply _ MeasurableSet.univ,
      ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    simp
  have he' : completedBody μ slot v active = b ∩ f ⁻¹' {1} := by
    ext r
    constructor
    · rintro ⟨hr,hEq⟩
      exact ⟨hr,by simp [he r hr,hEq]⟩
    · rintro ⟨hr,hu⟩
      let _ : IsFiniteMeasure (Measure.sum (fun i => (r i).law μ)) := isFiniteMeasure_of_le _ hr.1.1
      refine ⟨hr,Measure.eq_of_le_of_measure_univ_eq hr.1.1 ?_⟩
      have hn : (Measure.sum (fun i => (r i).law μ)) univ ≠ ∞ :=
        ne_top_of_le_ne_top (measure_ne_top μ _) (hr.1.1 _)
      apply (ENNReal.toReal_eq_toReal_iff' hn (measure_ne_top μ _)).mp
      change (Measure.sum (fun i => (r i).law μ)).real univ = μ.real univ
      simpa [he r hr] using hu
  rw [he']
  exact (hf.preimage_isClosed_of_isClosed hb isClosed_singleton).isCompact

include hv in
theorem completedBody_slot_eq (r : ℕ→DominatedRawRow μ)
    (hr : r∈completedBody μ slot v active) (s : Fin n) (j : J) :
    (∑' i, if slot i s=j then (r i).law μ univ else 0) = v j := by
  let q := fun j => ∑' i, if slot i s=j then (r i).law μ univ else 0
  have hq : ∑' j, q j=1 := by
    rw [show (∑' j, q j) = ∑' i, ∑' j, if slot i s=j then (r i).law μ univ else 0 from ENNReal.tsum_comm]
    have he (i : ℕ) : (∑' j, if slot i s=j then (r i).law μ univ else 0) = (r i).law μ univ := by
      rw [tsum_eq_single (slot i s)]
      · simp
      · intro k hk
        simp [Ne.symm hk]
    rw [tsum_congr he,← Measure.sum_apply _ MeasurableSet.univ,hr.2,measure_univ]
  apply le_antisymm (hr.1.1.2 s j)
  by_contra! hj
  change q j < v j at hj
  have hh := ENNReal.tsum_lt_tsum (hq.trans_ne ENNReal.one_ne_top) (hr.1.1.2 s) hj
  rw [hq,hv] at hh
  exact (lt_irrefl _ hh)

#print axioms completedBody_compact
#print axioms completedBody_slot_eq
def SlotBudgetRows (r : ℕ→Measure X) : Prop :=
  Measure.sum r=μ ∧
  (∀ (s : Fin n) (j : J), (∑' i, if slot i s=j then r i univ else 0)=v j) ∧
  (∀ i, i∉active → r i univ=0)

theorem slotBudget_to_completed (r : ℕ→Measure X)
    (h : SlotBudgetRows μ slot v active r) :
    ∃ R ∈ completedBody μ slot v active, ∀ i, (R i).law μ = r i := by
  have hle (i : ℕ) : r i ≤ μ := (Measure.le_sum r i).trans_eq h.1
  let R (i : ℕ) := dominatedRawRow_of_law μ (r i) (hle i)
  have hR : (fun i => (R i).law μ)=r := funext fun i => dominatedRawRow_of_law_exact μ (r i) (hle i)
  refine ⟨R,?_,congrFun hR⟩
  change ((Measure.sum (fun i => (R i).law μ) ≤ μ ∧
      ∀ s j, (∑' i, if slot i s=j then ((fun l => (R l).law μ) i) univ else 0) ≤ v j) ∧
      ∀ i, i∉active → ((fun l => (R l).law μ) i) univ=0) ∧ Measure.sum (fun i => (R i).law μ)=μ
  rw [hR]
  exact ⟨⟨⟨h.1.le,fun s j => (h.2.1 s j).le⟩,h.2.2⟩,h.1⟩

include hv in
theorem slotBudget_row_optimum (ha : InjOn slot active)
    (w : ℕ→X→ℝ≥0∞) (hw : ∀ i, Measurable (w i)) (hwB : ∀ i x, w i x≤1)
    (r₀ : ℕ→Measure X) (h₀ : SlotBudgetRows μ slot v active r₀) :
    ∃ r : ℕ→Measure X, SlotBudgetRows μ slot v active r ∧
      ∀ r' : ℕ→Measure X, SlotBudgetRows μ slot v active r' →
        (∑' i, rowMomentRead (w i) (r' i)) ≤ ∑' i, rowMomentRead (w i) (r i) := by
  obtain ⟨R₀,hR₀,_⟩ := slotBudget_to_completed μ slot v active r₀ h₀
  let f := fun R : ℕ→DominatedRawRow μ => ∑' i, rowMomentRead (w i) ((R i).law μ)
  have hf : ContinuousOn f (completedBody μ slot v active) :=
    (countRowScore_continuousOn μ slot v active ha w hw hwB hv).mono (fun _ h => h.1)
  obtain ⟨R,hR,hMax⟩ := (completedBody_compact μ slot v hv active ha).exists_isMaxOn ⟨R₀,hR₀⟩ hf
  let r i := (R i).law μ
  refine ⟨r,⟨hR.2,fun s j => completedBody_slot_eq μ slot v hv active R hR s j,hR.1.2⟩,?_⟩
  intro r' hr'
  obtain ⟨Z,hZ,hZ'⟩ := slotBudget_to_completed μ slot v active r' hr'
  have he : f Z = ∑' i, rowMomentRead (w i) (r' i) := tsum_congr fun i => congrArg _ (hZ' i)
  exact he ▸ hMax hZ

include hv in
theorem slotBudget_actual_partition_optimum (ha : InjOn slot active)
    (hAtom : EventAtomlessOn μ (univ : Set X))
    (w : ℕ→X→ℝ≥0∞) (hw : ∀ i, Measurable (w i)) (hwB : ∀ i x, w i x≤1)
    (r₀ : ℕ→Measure X) (h₀ : SlotBudgetRows μ slot v active r₀) :
    ∃ C : MeasureCellPartition (univ : Set X) ℕ,
      SlotBudgetRows μ slot v active (fun i => μ.restrict (C.cells i)) ∧
      ∀ r' : ℕ→Measure X, SlotBudgetRows μ slot v active r' →
        (∑' i, rowMomentRead (w i) (r' i)) ≤ ∑' i, rowMomentRead (w i) (μ.restrict (C.cells i)) := by
  obtain ⟨r,hr,hMax⟩ := slotBudget_row_optimum μ slot v hv active ha w hw hwB r₀ h₀
  obtain ⟨C,he⟩ := countable_actual_moment_assignment μ hAtom
    (n := fun _ => 1) (fun i _ => w i) (fun i _ => hw i) (fun i _ => hwB i) r hr.1
  have hm (i : ℕ) : μ.restrict (C.cells i) univ = r i univ := by
    have _ : IsFiniteMeasure (r i) := isFiniteMeasure_of_le _ ((Measure.le_sum r i).trans_eq hr.1)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (he.1 i)
  have hs : Measure.sum (fun i => μ.restrict (C.cells i))=μ := by
    rw [← Measure.restrict_iUnion C.disjoint C.measurable,C.cover,Measure.restrict_univ]
  refine ⟨C,⟨hs,fun s j => ?_,fun i hi => (hm i).trans (hr.2.2 i hi)⟩,?_⟩
  · simpa only [hm] using hr.2.1 s j
  · intro r' hr'
    have hf : (∑' i, rowMomentRead (w i) (μ.restrict (C.cells i))) = ∑' i, rowMomentRead (w i) (r i) :=
      tsum_congr (fun i => he.2 i 0)
    rw [hf]
    exact hMax r' hr'

#print axioms slotBudget_row_optimum
#print axioms slotBudget_actual_partition_optimum

end CompactPart
section Assembly
variable (μ : Measure X) [IsProbabilityMeasure μ] [Countable J]
variable (v : J→ℝ≥0∞) (hv : ∑' j, v j=1)

theorem partition_reader_exists (C : MeasureCellPartition (univ : Set X) ℕ) :
    ∃ d : X→ℕ, Measurable d ∧ ∀ i, d ⁻¹' {i}=C.cells i := by
  have hex (x : X) : ∃ i, x∈C.cells i := mem_iUnion.1 (C.cover.symm ▸ mem_univ x)
  let d := fun x => (hex x).choose
  have he (i : ℕ) : d ⁻¹' {i} = C.cells i := by
    ext x
    have hx : x∈C.cells (d x) := (hex x).choose_spec
    change (d x=i) ↔ x∈C.cells i
    exact ⟨fun e => e ▸ hx,fun hi => by
      by_contra hn
      exact disjoint_left.1 (C.disjoint hn) hx hi⟩
  refine ⟨d,?_ ,he⟩
  intro S hS
  have h : d ⁻¹' S = ⋃ i : S, d ⁻¹' {i.val} := by ext x; simp
  rw [h]
  exact MeasurableSet.iUnion fun i => he i.val ▸ C.measurable i.val

def CountProb (p : CountVector J n→X→ℝ≥0∞) : Prop :=
    (∀ k, Measurable (p k)) ∧ (∀ x, (∑' k, p k x)=1) ∧
      ∀ j, (∫⁻ x, ∑' k, p k x * ((k.val j : ℝ≥0∞)/(n:ℝ≥0∞)) ∂μ)=v j

def ProbScore (w : CountVector J n→X→ℝ≥0∞) (p : CountVector J n→X→ℝ≥0∞) :=
    (∫⁻ x, ∑' k, p k x*w k x ∂μ).toReal

def ActualCountScore (w : CountVector J n→X→ℝ≥0∞) (L : X→Fin n→J) :=
    (∫⁻ x, w (tupleCount (L x)) x ∂μ).toReal

def BudgetLabelMap (L : X→Fin n→J) : Prop :=
    (∀ s j, MeasurableSet {x | L x s=j}) ∧ (∀ s j, μ {x | L x s=j}=v j)

theorem finite_random_rows_countProb_of_rows (r : CountVector J n→Measure X)
    (hr : countBudgetRows μ v r) :
    ∃ p, CountProb μ v p ∧ ∀ k, μ.withDensity (p k)=r k := by
  obtain ⟨p,hp,hS,he⟩ := finite_random_rows_exact_density μ r hr.1
  refine ⟨p,⟨hp,hS,fun j => ?_⟩,he⟩
  rw [← finite_random_rows_weighted μ p hp (fun k _ => (k.val j:ℝ≥0∞)/(n:ℝ≥0∞))
    (fun _ => measurable_const)]
  simpa only [he,lintegral_const] using hr.2 j

theorem finite_random_rows_countProb_to_rows (p : CountVector J n→X→ℝ≥0∞)
    (hp : CountProb μ v p) : countBudgetRows μ v (fun k => μ.withDensity (p k)) := by
  refine ⟨finite_random_rows_from_actual_density μ p hp.1 hp.2.1,fun j => ?_⟩
  rw [← show (∑' k : CountVector J n, ∫⁻ _x, (k.val j:ℝ≥0∞)/(n:ℝ≥0∞) ∂(μ.withDensity (p k))) =
      (∑' k, ((k.val j:ℝ≥0∞)/(n:ℝ≥0∞))* μ.withDensity (p k) univ) by simp only [lintegral_const]]
  exact (finite_random_rows_weighted μ p hp.1 (fun k _ => (k.val j:ℝ≥0∞)/(n:ℝ≥0∞))
    (fun _ => measurable_const)).trans (hp.2.2 j)

theorem actual_count_delta (L : X→Fin n→J) (hL : BudgetLabelMap μ v L) :
    ∃ p, CountProb μ v p ∧
      ∀ (w : CountVector J n→X→ℝ≥0∞), ProbScore μ w p = ActualCountScore μ w L := by
  classical
  let t := fun x => tupleCount (L x)
  let p := fun k x => if t x=k then (1:ℝ≥0∞) else 0
  have hL₀ (a : Fin n→J) : MeasurableSet {x | L x=a} := by
    rw [show {x | L x=a} = ⋂ s, {x | L x s=a s} by ext x; simp [funext_iff]]
    exact MeasurableSet.iInter fun s => hL.1 s (a s)
  have ht (k : CountVector J n) : MeasurableSet {x | t x=k} := by
    rw [show {x | t x=k} = ⋃ (a : Fin n→J) (_ : tupleCount a=k), {x | L x=a} by
      ext x
      simp only [mem_ofPred_eq,mem_iUnion,t]
      exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨a,h,h'⟩ => h' ▸ h⟩]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun _ => hL₀ a
  have he (a : CountVector J n→ℝ≥0∞) (x : X) : (∑' k, p k x*a k)=a (t x) := by
    rw [tsum_eq_single (t x)]
    · simp [p]
    · intro k hk
      simp [p,Ne.symm hk]
  have hw (j : J) : ∫⁻ x, ((t x).val j:ℝ≥0∞)/(n:ℝ≥0∞) ∂μ = v j := by
    have hN : (n:ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have he' (x : X) : ((t x).val j:ℝ≥0∞)/(n:ℝ≥0∞) =
        (n:ℝ≥0∞)⁻¹ * ∑ s : Fin n, {z | L z s=j}.indicator (fun _ => (1:ℝ≥0∞)) x := by
      simp only [t,tupleCount_apply,Nat.cast_sum,div_eq_mul_inv,indicator_apply,mem_ofPred_eq]
      rw [mul_comm _ ((n:ℝ≥0∞)⁻¹)]
      congr 1
      exact Finset.sum_congr rfl (fun s _ => by by_cases h : L x s=j <;> simp [h])
    simp_rw [he']
    rw [lintegral_const_mul' _ _ hN,lintegral_finsetSum _
      (fun s _ => measurable_const.indicator (hL.1 s j))]
    simp_rw [lintegral_indicator (hL.1 _ j),lintegral_const,one_mul,Measure.restrict_apply_univ,hL.2]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top _),one_mul]
  refine ⟨p,⟨fun k => measurable_const.ite (ht k) measurable_const,fun x => ?_,
    fun j => ?_⟩,fun w => ?_⟩
  · simpa using he (fun _ => 1) x
  · simp_rw [he]
    exact hw j
  · unfold ProbScore ActualCountScore
    exact congrArg ENNReal.toReal (lintegral_congr (fun x => he (fun k => w k x) x))

include hv in
theorem countProb_actual_max (hAtom : EventAtomlessOn μ (univ : Set X))
    (w : CountVector J n→X→ℝ≥0∞) (hw : ∀ k, Measurable (w k)) (hb : ∀ k x, w k x≤1)
    (p₀ : CountVector J n→X→ℝ≥0∞) (h₀ : CountProb μ v p₀) :
    ∃ L, BudgetLabelMap μ v L ∧ ∃ p, CountProb μ v p ∧
      ProbScore μ w p=ActualCountScore μ w L ∧
      ∀ p', CountProb μ v p' → ProbScore μ w p'≤ProbScore μ w p := by
  let r₀ := fun k => μ.withDensity (p₀ k)
  have hr₀ := finite_random_rows_countProb_to_rows μ v p₀ h₀
  let u := fun i => w (tupleCount (slotCode n J i))
  have hs₀ : SlotBudgetRows μ (slotCode n J) v (slotActive n J) (countsToSlots r₀) :=
    ⟨(countsToSlots_sum r₀).trans hr₀.1,fun s j => (countsToSlots_slot r₀ s j).trans (hr₀.2 j),
      countsToSlots_active r₀⟩
  obtain ⟨C,hC,hMax⟩ := slotBudget_actual_partition_optimum μ (slotCode n J) v hv (slotActive n J)
    slotCode_injOn hAtom u (fun _ => hw _) (fun _ => hb _) _ hs₀
  obtain ⟨d,md,hd⟩ := partition_reader_exists C
  let L := fun x => slotCode n J (d x)
  have hS (s : Fin n) (j : J) :
      {x | L x s=j} = ⋃ (i : ℕ) (_ : slotCode n J i s=j), C.cells i := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,L,← hd,mem_preimage,mem_singleton_iff]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨i,h,he⟩ => he.symm ▸ h⟩
  have hL : BudgetLabelMap μ v L := by
    refine ⟨fun s j => (hS s j).symm ▸ MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => C.measurable i)),?_⟩
    intro s j
    have H (i : ℕ) : μ (⋃ _ : slotCode n J i s=j, C.cells i) =
        if slotCode n J i s=j then (μ.restrict (C.cells i)) univ else 0 := by
      by_cases h : slotCode n J i s=j <;> simp [h]
    rw [hS,measure_iUnion]
    · simp_rw [H]
      exact hC.2.1 s j
    · intro i k hik
      exact (C.disjoint hik).mono (iUnion_subset fun _ => le_rfl) (iUnion_subset fun _ => le_rfl)
    · intro i
      exact MeasurableSet.iUnion fun _ => C.measurable i
  obtain ⟨p,hp,hScore⟩ := actual_count_delta μ v L hL
  refine ⟨L,hL,p,hp,hScore w,fun p' h' => ?_⟩
  let r' := fun k => μ.withDensity (p' k)
  have hr' := finite_random_rows_countProb_to_rows μ v p' h'
  have hs' : SlotBudgetRows μ (slotCode n J) v (slotActive n J) (countsToSlots r') :=
    ⟨(countsToSlots_sum r').trans hr'.1,fun s j => (countsToSlots_slot r' s j).trans (hr'.2 j),
      countsToSlots_active r'⟩
  have he (q : ℕ→Measure X) (hq : Measure.sum q=μ) :
      (∑' i, rowMomentRead (u i) (q i)) = (∑' i, ∫⁻ x, u i x ∂(q i)).toReal := by
    have hn (i : ℕ) : (∫⁻ x, u i x ∂(q i)) ≠ ∞ := by
      have _ : IsFiniteMeasure (q i) := isFiniteMeasure_of_le _ ((Measure.le_sum q i).trans_eq hq)
      exact ne_top_of_le_ne_top (measure_ne_top (q i) univ) (by simpa using
        (lintegral_mono (μ:=q i) (hb (tupleCount (slotCode n J i)))))
    exact (ENNReal.tsum_toReal_eq hn).symm
  have hRight : (∑' i, ∫⁻ x, u i x ∂(μ.restrict (C.cells i))) =
      ∫⁻ x, w (tupleCount (L x)) x ∂μ := by
    have H (i : ℕ) : (∫⁻ x, u i x ∂(μ.restrict (C.cells i))) =
        ∫⁻ x, w (tupleCount (L x)) x ∂(μ.restrict (C.cells i)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (C.measurable i)] with x hx
      rw [← hd i] at hx
      change d x=i at hx
      simp [u,L,hx]
    rw [tsum_congr H,← lintegral_sum_measure,← Measure.restrict_iUnion C.disjoint C.measurable,
      C.cover,Measure.restrict_univ]
  have hLeft : (∑' i, ∫⁻ x, u i x ∂(countsToSlots r' i)) =
      ∫⁻ x, ∑' k, p' k x*w k x ∂μ :=
    (countsToSlots_moment r' w hw).trans (finite_random_rows_weighted μ p' h'.1 w hw)
  rw [hScore w]
  simpa only [he _ hs'.1,he _ hC.1,hLeft,hRight,ProbScore,ActualCountScore] using
    hMax (countsToSlots r') hs'

#print axioms countProb_actual_max
end Assembly

section GraphEndpoint
open ProbabilityTheory
open InvariantsUniversality.Transport.Transfer InvariantsUniversality.Transport.ConditionalRead
open InvariantsUniversality.Transport.IndependentGraphBudget
variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable [Nonempty X] [StandardBorelSpace X]
variable (π : Measure (X×Y)) [IsProbabilityMeasure π] [NullSingletonClass π.fst]
variable {n₁ : ℕ} [NeZero n₁]

abbrev GraphLabels := Option (graphMassAtom π.snd)
local instance graphMassAtomsCountable : Countable (graphMassAtom π.snd) :=
  graphMassAtom_countable π.snd
local instance graphLabelCountable : Countable (GraphLabels π) := inferInstanceAs
  (Countable (Option (graphMassAtom π.snd)))
local instance graphLabelDecEq : DecidableEq (GraphLabels π) := Classical.decEq _
local instance graphSlotEncodable : Encodable (Fin n₁→GraphLabels π) := Encodable.ofCountable _

def atomicLabel {Z : Type*} [MeasurableSpace Z] (m : Measure Z) (z : Z) :
    Option (graphMassAtom m) :=
  if h : m {z}≠0 then some ⟨z,h⟩ else none

theorem atomicLabel_fibers {Z : Type*} [MeasurableSpace Z] (m : Measure Z) :
    (∀ a : graphMassAtom m, atomicLabel m ⁻¹' {some a}={a.val}) ∧
      atomicLabel m ⁻¹' {none}={z | m {z}≠0}ᶜ := by
  constructor
  · intro a
    ext z
    by_cases hz : m {z}=0
    · have h : z≠a.val := fun he => a.2 (he ▸ hz)
      simp [atomicLabel,hz,h]
    · simp [atomicLabel,hz,Subtype.ext_iff]
  · ext z
    by_cases hz : m {z}=0 <;> simp [atomicLabel,hz]

def graphLabelQuota (j : GraphLabels π) :=
  match j with
  | .none => π.snd {y | π.snd {y}≠0}ᶜ
  | .some a => π.snd {a.val}

theorem graphLabelQuota_sum : ∑' j, graphLabelQuota π j=1 := by
  have hF := atomicLabel_fibers π.snd
  have hM (j : GraphLabels π) : MeasurableSet (atomicLabel π.snd ⁻¹' {j}) := by
    cases j with
    | none =>
      rw [hF.2]
      exact (Set.countable_coe_iff.mp (graphMassAtom_countable π.snd)).measurableSet.compl
    | some a => rw [hF.1]; exact measurableSet_singleton _
  have hQ (j : GraphLabels π) : graphLabelQuota π j=π.snd (atomicLabel π.snd ⁻¹' {j}) := by
    cases j with
    | none => rw [hF.2]; rfl
    | some a => rw [hF.1]; rfl
  rw [tsum_congr hQ,← measure_iUnion
    (fun a b hab => (disjoint_singleton.mpr hab).preimage _) hM]
  have he : (⋃ j : GraphLabels π, atomicLabel π.snd ⁻¹' {j})=univ := by ext x; simp
  rw [he,measure_univ]

def graphCountPayoff (k : CountVector (GraphLabels π) n₁) (x : X) :=
    ∑' a : graphMassAtom π.snd, min (stdCondKernel π x {a.val})
      ((k.val (some a):ℝ≥0∞)/(n₁:ℝ≥0∞))

theorem graphCountPayoff_measurable (k : CountVector (GraphLabels π) n₁) :
    Measurable (graphCountPayoff π k) :=
  Measurable.tsum fun a => ((stdCondKernel π).measurable_coe (measurableSet_singleton a.val)).min
    measurable_const

theorem graphCountPayoff_le_one (k : CountVector (GraphLabels π) n₁) (x : X) :
    graphCountPayoff π k x≤1 := by
  have H := measure_iUnion (μ := stdCondKernel π x)
    (fun a b (hab : a≠b) => disjoint_singleton.mpr (fun e => hab (Subtype.ext e)))
    (fun a : graphMassAtom π.snd => measurableSet_singleton a.val)
  exact (ENNReal.tsum_le_tsum (fun _ => min_le_left _ _)).trans (H.symm.trans_le (by rw [← measure_univ (μ:=stdCondKernel π x)]; exact measure_mono (subset_univ _)))

theorem graphActual_labels (T : Fin n₁→X→Y)
    (hT : ∀ j, MeasurePreserving (T j) π.fst π.snd) :
    BudgetLabelMap π.fst (graphLabelQuota π) (fun x j => atomicLabel π.snd (T j x)) := by
  have H := atomicLabel_fibers π.snd
  have mA : MeasurableSet {y | π.snd {y}≠0} :=
    (Set.countable_coe_iff.mp (graphMassAtom_countable π.snd)).measurableSet
  have Hb (j : Fin n₁) (a : GraphLabels π) :
      {x | atomicLabel π.snd (T j x)=a} = (T j) ⁻¹' (atomicLabel π.snd ⁻¹' {a}) := rfl
  constructor
  · intro j a
    rw [Hb]
    refine (hT j).measurable ?_
    cases a with
    | none => rw [H.2]; exact mA.compl
    | some a => rw [H.1]; exact measurableSet_singleton _
  · intro j a
    rw [Hb]
    have m : MeasurableSet (atomicLabel π.snd ⁻¹' {a}) := by
      cases a with
      | none => rw [H.2]; exact mA.compl
      | some a => rw [H.1]; exact measurableSet_singleton _
    rw [← Measure.map_apply (hT j).measurable m,(hT j).map_eq]
    cases a with
    | none => rw [H.2]; rfl
    | some a => rw [H.1]; rfl

theorem graphCountPayoff_eq_overlap
    (T : Fin n₁→X→Y) (mT : ∀ j, Measurable (T j)) (L : X→Fin n₁→GraphLabels π)
    (h : ∀ (j : Fin n₁) (a : graphMassAtom π.snd),
      {x | T j x=a.val} =ᵐ[π.fst] {x | L x j=some a}) :
    ActualCountScore π.fst (graphCountPayoff π) L =
      ∑' a : graphMassAtom π.snd, graphConditionalAtomOverlap π.fst (stdCondKernel π) T a.val := by
  classical
  have he (a : graphMassAtom π.snd) :
      (fun x => min (stdCondKernel π x {a.val})
        (((tupleCount (L x)).val (some a):ℝ≥0∞)/(n₁:ℝ≥0∞))) =ᵐ[π.fst]
      (fun x => min (stdCondKernel π x {a.val}) (graphCountDensity T a.val x)) := by
    filter_upwards [ae_all_iff.mpr (fun j => h j a)] with x hx
    congr 1
    have H : (tupleCount (L x)).val (some a)=graphBudgetCount T x a.val := by
      rw [tupleCount_apply]
      unfold graphBudgetCount
      calc
        _ = ∑ j : Fin n₁, if T j x=a.val then (1:ℕ) else 0 :=
          Finset.sum_congr rfl fun j _ =>
            congrArg (fun p : Prop => @ite ℕ p (Classical.propDecidable p) 1 0) ((hx j).symm)
        _ = _ := by simp only [Finset.sum_boole,Nat.cast_id]
    rw [H,graphCountDensity,div_eq_mul_inv,mul_comm]
  change (∫⁻ x, ∑' a : graphMassAtom π.snd, min (stdCondKernel π x {a.val})
    (((tupleCount (L x)).val (some a):ℝ≥0∞)/(n₁:ℝ≥0∞)) ∂π.fst).toReal = _
  have hSum : (fun x => ∑' a : graphMassAtom π.snd, min (stdCondKernel π x {a.val})
      (((tupleCount (L x)).val (some a):ℝ≥0∞)/(n₁:ℝ≥0∞))) =ᵐ[π.fst]
      (fun x => ∑' a : graphMassAtom π.snd, min (stdCondKernel π x {a.val}) (graphCountDensity T a.val x)) := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    exact tsum_congr hx
  have mF (a : graphMassAtom π.snd) := ((stdCondKernel π).measurable_coe
    (measurableSet_singleton a.val)).min (graphCountDensity_measurable T mT a.val)
  have hK (x : X) (a : graphMassAtom π.snd) : stdCondKernel π x {a.val}≤1 := by
    rw [← measure_univ (μ:=stdCondKernel π x)]
    exact measure_mono (subset_univ _)
  rw [lintegral_congr_ae hSum,lintegral_tsum (fun a => (mF a).aemeasurable),
    ENNReal.tsum_toReal_eq (fun a => ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞)≠∞)
      (by simpa using (lintegral_mono (μ:=π.fst)
        (fun x => (min_le_left _ _).trans (hK x a)))))]
  apply tsum_congr
  intro a
  rw [← integral_toReal (mF a).aemeasurable
    (ae_of_all _ fun x => lt_of_le_of_lt ((min_le_left _ _).trans (hK x a)) ENNReal.one_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (min (stdCondKernel π x {a.val}) (graphCountDensity T a.val x)).toReal =
      min ((stdCondKernel π x).real {a.val}) ((graphBudgetCount T x a.val:ℝ)/(n₁:ℝ))
    rw [ENNReal.toReal_min (measure_ne_top _ _) (graphCountDensity_ne_top _ _ _),
      graphCountDensity_toReal]
    rfl

theorem finite_graph_budget_actual_minmax
    (hRow : ∀ᵐ x ∂π.fst, ∀ y : Y, π.snd {y}=0 → stdCondKernel π x {y}=0) :
    ∃ T : Fin n₁→X→Y, (∀ j, MeasurePreserving (T j) π.fst π.snd) ∧
      ∃ p : CountVector (GraphLabels π) n₁→X→ℝ≥0∞,
      CountProb π.fst (graphLabelQuota π) p ∧
      graphBudgetTV π (graphBudgetAverage π.fst T) = 1-ProbScore π.fst (graphCountPayoff π) p ∧
      (∀ p' : CountVector (GraphLabels π) n₁→X→ℝ≥0∞, CountProb π.fst (graphLabelQuota π) p' →
        ProbScore π.fst (graphCountPayoff π) p' ≤ ProbScore π.fst (graphCountPayoff π) p) ∧
      ∀ T' : Fin n₁→X→Y, (∀ j, MeasurePreserving (T' j) π.fst π.snd) →
        graphBudgetTV π (graphBudgetAverage π.fst T) ≤ graphBudgetTV π (graphBudgetAverage π.fst T') := by
  obtain ⟨U,hU⟩ := physical_finite_atomless_push π.fst π.snd (by rw [measure_univ,measure_univ])
  obtain ⟨p₀,hp₀,_⟩ := actual_count_delta π.fst (graphLabelQuota π) _
    (graphActual_labels π (fun _ : Fin n₁ => U) (fun _ => hU))
  obtain ⟨L,hL,p,hp,hScore,hMax⟩ := countProb_actual_max π.fst (graphLabelQuota π) (graphLabelQuota_sum π)
    (physical_null_singletons_event_atomless π.fst) (graphCountPayoff π)
    (graphCountPayoff_measurable π) (graphCountPayoff_le_one π) p₀ hp₀
  choose T hT hEq using fun j => graph_label_physical_fill π.fst π.snd (fun x => L x j)
    (hL.1 j) (fun a => hL.2 j (some a)) (hL.2 j none)
  have hTV := graphTV_of_actual_joining_under_row_atoms π hRow T (fun j => (hT j).measurable)
  rw [← graphCountPayoff_eq_overlap π T (fun j => (hT j).measurable) L hEq,← hScore] at hTV
  refine ⟨T,hT,p,hp,hTV,hMax,?_⟩
  intro T' hT'
  let L' := fun x j => atomicLabel π.snd (T' j x)
  obtain ⟨p',hp',hS'⟩ := actual_count_delta π.fst (graphLabelQuota π) L' (graphActual_labels π T' hT')
  have H' (j : Fin n₁) (a : graphMassAtom π.snd) : {x | T' j x=a.val} =ᵐ[π.fst] {x | L' x j=some a} :=
    Eventually.of_forall fun x => by
      have e := Set.ext_iff.mp ((atomicLabel_fibers π.snd).1 a) (T' j x)
      exact propext e.symm
  rw [hTV,graphTV_of_actual_joining_under_row_atoms π hRow T' (fun j => (hT' j).measurable),
    ← graphCountPayoff_eq_overlap π T' (fun j => (hT' j).measurable) L' H',← hS']
  exact sub_le_sub_left (hMax p' hp') _

#print axioms finite_graph_budget_actual_minmax
end GraphEndpoint

end
end InvariantsUniversality.Transport.CountBudget
public section
open Set Filter Function MeasureTheory
open scoped ENNReal BigOperators Topology
open InvariantsUniversality.Transport.IndependentGraphBudget
open InvariantsUniversality.Transport.ConditionalRead
namespace InvariantsUniversality.Transport.CountBudget
noncomputable section
variable {X : Type*} [MeasurableSpace X]
set_option linter.unusedSectionVars false

def gridCumulative (p : ℕ→X→ℝ≥0∞) (k : ℕ) (x : X) :=
    ∑ i ∈ Finset.range k, (p i x).toReal

theorem gridCumulative_mono (p : ℕ→X→ℝ≥0∞) (x : X) :
    Monotone fun i => gridCumulative p i x :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => ENNReal.toReal_nonneg)

theorem gridCumulative_tendsto (p : ℕ→X→ℝ≥0∞)
    (hp : ∀ x, (∑' i, p i x)=1) (x : X) :
    Tendsto (fun k => gridCumulative p k x) atTop (𝓝 1) := by
  have hf := (hp x).trans_ne ENNReal.one_ne_top
  have hm := (ENNReal.summable_toReal hf).hasSum.tendsto_sum_nat
  have he : (∑' i, (p i x).toReal)=1 := by
    rw [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf),hp,ENNReal.toReal_one]
  exact he ▸ hm

theorem gridCumulative_le_one (p : ℕ→X→ℝ≥0∞)
    (hp : ∀ x, (∑' i, p i x)=1) (k : ℕ) (x : X) : gridCumulative p k x≤1 := by
  have h : ∀ᶠ i in atTop, gridCumulative p k x≤gridCumulative p i x :=
    (eventually_ge_atTop k).mono (fun _ hi => gridCumulative_mono p x hi)
  exact ge_of_tendsto (gridCumulative_tendsto p hp x) h

private def gridHit (p : ℕ→X→ℝ≥0∞) (z : X×ℝ) (i : ℕ) :=
    z.2≤gridCumulative p (i+1) z.1 ∨ (i=0 ∧ z.2∉Ioo (0:ℝ) 1)

private theorem gridHit_exists (p : ℕ→X→ℝ≥0∞) (hp : ∀ x, (∑' i, p i x)=1) (z : X×ℝ) :
    ∃ i, gridHit p z i := by
  by_cases h : z.2 ∈ Ioo (0:ℝ) 1
  · obtain ⟨k,hk⟩ := ((gridCumulative_tendsto p hp z.1).eventually_const_lt h.2).exists
    exact ⟨k,Or.inl (hk.le.trans (gridCumulative_mono p z.1 (Nat.le_succ k)))⟩
  · exact ⟨0,Or.inr ⟨rfl,h⟩⟩

def gridLabel (p : ℕ→X→ℝ≥0∞) (hp : ∀ x, (∑' i, p i x)=1) (z : X×ℝ) : ℕ := by
  classical
  exact Nat.find (gridHit_exists p hp z)

theorem gridLabel_measurable (p : ℕ→X→ℝ≥0∞) (hp : ∀ x, (∑' i, p i x)=1)
    (hm : ∀ i, Measurable (p i)) : Measurable (gridLabel p hp) := by
  classical
  have hB (i : ℕ) : MeasurableSet {z : X×ℝ | gridHit p z i} := by
    have H : MeasurableSet {z : X×ℝ | z.2≤gridCumulative p (i+1) z.1} :=
      measurableSet_le measurable_snd ((Finset.measurable_sum _ (fun j _ => (hm j).ennreal_toReal)).comp measurable_fst)
    by_cases hi : i=0
    · have he : {z : X×ℝ | gridHit p z i} =
          {z : X×ℝ | z.2≤gridCumulative p (i+1) z.1} ∪ (Prod.snd ⁻¹' Ioo (0:ℝ) 1)ᶜ := by
        ext z; simp [gridHit,hi]
      exact he.symm ▸ H.union (measurable_snd measurableSet_Ioo).compl
    · simpa [gridHit,hi] using H
  unfold gridLabel
  exact Measurable.find (f := fun i _ => i) (fun _ => measurable_const) hB (gridHit_exists p hp)

theorem gridLabel_eq_iff (p : ℕ→X→ℝ≥0∞) (hp : ∀ x, (∑' i, p i x)=1)
    {x : X} {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) (k : ℕ) :
    gridLabel p hp (x,u)=k ↔ u∈Ioc (gridCumulative p k x) (gridCumulative p (k+1) x) := by
  classical
  let h := gridHit_exists p hp (x,u)
  have hh (i : ℕ) : gridHit p (x,u) i ↔ u≤gridCumulative p (i+1) x := by simp [gridHit,hu]
  change Nat.find h=k ↔ _
  constructor
  · intro he
    have hR := hh k |>.mp (he ▸ Nat.find_spec h)
    have hL : gridCumulative p k x<u := by
      cases k with
      | zero => simpa [gridCumulative] using hu.1
      | succ k =>
        have hno := Nat.find_min h (show k<Nat.find h from he.symm ▸ Nat.lt_succ_self k)
        exact lt_of_not_ge (fun hb => hno ((hh k).2 hb))
    exact ⟨hL,hR⟩
  · intro hx
    apply le_antisymm (Nat.find_min' h ((hh k).2 hx.2))
    by_contra! hlt
    have hr := (hh _).mp (Nat.find_spec h)
    exact hx.1.not_ge (hr.trans (gridCumulative_mono p x (Nat.succ_le_of_lt hlt)))

theorem gridLabel_uniform (p : ℕ→X→ℝ≥0∞) (hp : ∀ x, (∑' i, p i x)=1) (x : X) (k : ℕ) :
    uniformReal {u | gridLabel p hp (x,u)=k} = p k x := by
  have hl : 0≤gridCumulative p k x := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hlr := gridCumulative_mono p x (Nat.le_succ k)
  have hr := gridCumulative_le_one p hp (k+1) x
  have he : {u | gridLabel p hp (x,u)=k} =ᵐ[uniformReal]
      Ioc (gridCumulative p k x) (gridCumulative p (k+1) x) :=
    ae_uniformReal_between.mono (fun _ hu => propext (gridLabel_eq_iff p hp hu k))
  rw [measure_congr he]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.ne_top_of_tsum_ne_top ((hp x).trans_ne ENNReal.one_ne_top) k)).mp
  rw [← measureReal_def,uniformReal_Ioc_real hl hlr hr]
  change (∑ i∈Finset.range (k+1),(p i x).toReal) - (∑ i∈Finset.range k,(p i x).toReal)=(p k x).toReal
  rw [Finset.sum_range_succ,add_sub_cancel_left]

#print axioms gridLabel_measurable
#print axioms gridLabel_uniform
section EncodeGrid
variable {J : Type*} [Encodable J] [Nonempty J] [DecidableEq J]
variable (p : J→X→ℝ≥0∞) (hp : ∀ x, (∑' j,p j x)=1)

def gridEncodedProb (i : ℕ) (x : X) : ℝ≥0∞ :=
    (Encodable.decode₂ J i).elim 0 (fun j => p j x)

include hp in
theorem gridEncodedProb_sum (x : X) : ∑' i, gridEncodedProb p i x=1 := by
  classical
  have e (i : ℕ) : gridEncodedProb p i x =
      ∑' j : (Encodable.encode : J→ℕ) ⁻¹' {i}, p j x := by
    cases h : Encodable.decode₂ J i with
    | none =>
      have _ : IsEmpty ↑((Encodable.encode : J→ℕ) ⁻¹' {i}) :=
        ⟨fun j => by
          have hJ := Encodable.decode₂_eq_some.mpr (show Encodable.encode (j.val : J)=i from j.2)
          rw [h] at hJ
          contradiction⟩
      simp [gridEncodedProb,h]
    | some j =>
      have hJ : Encodable.encode j=i := Encodable.decode₂_eq_some.mp h
      have he : ∀ b : (Encodable.encode : J→ℕ) ⁻¹' {i}, b = ⟨j,hJ⟩ :=
        fun b => Subtype.ext (Encodable.encode_injective (b.2.trans hJ.symm))
      rw [tsum_eq_single (⟨j,hJ⟩ : (Encodable.encode : J→ℕ) ⁻¹' {i})]
      · simp [gridEncodedProb,h]
      · exact fun b hb => (hb (he b)).elim
  exact (tsum_congr e).trans ((ENNReal.tsum_fiberwise (fun j : J => p j x)
    (Encodable.encode : J→ℕ)).trans (hp x))

theorem gridEncodedProb_measurable (hm : ∀ j, Measurable (p j)) (i : ℕ) :
    Measurable (gridEncodedProb p i) := by
  unfold gridEncodedProb
  cases h : Encodable.decode₂ J i with
  | none => exact measurable_const
  | some j => exact hm j

def gridDecode (i : ℕ) : J :=
    (Encodable.decode₂ J i).getD (Classical.choice inferInstance)

def gridLabelGeneral (z : X×ℝ) : J :=
    gridDecode (gridLabel (gridEncodedProb p) (gridEncodedProb_sum p hp) z)

theorem gridGeneral_valid (x : X) :
    ∀ᵐ u ∂uniformReal, gridLabel (gridEncodedProb p) (gridEncodedProb_sum p hp) (x,u) ∈
        range (Encodable.encode : J→ℕ) := by
  let q := fun u => gridLabel (gridEncodedProb p) (gridEncodedProb_sum p hp) (x,u)
  have h0 (i : ℕ) : i∉range (Encodable.encode : J→ℕ) → uniformReal {u | q u=i}=0 := by
    intro hi
    have hd : Encodable.decode₂ J i=none := by
      by_contra hh
      exact hi ((Encodable.decode₂_ne_none_iff).mp hh)
    exact (gridLabel_uniform _ _ x i).trans (by simp [gridEncodedProb,hd])
  have hEq : q ⁻¹' (range (Encodable.encode : J→ℕ))ᶜ =
      ⋃ i : ↑((range (Encodable.encode : J→ℕ))ᶜ), {u | q u=i.1} := by
    ext u
    simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨q u,h⟩,rfl⟩,fun ⟨i,h⟩ => h.symm ▸ i.2⟩
  refine ae_iff.mpr ?_
  have hh : {u | gridLabel (gridEncodedProb p) (gridEncodedProb_sum p hp) (x,u) ∉
        range (Encodable.encode : J→ℕ)} = q ⁻¹' (range (Encodable.encode : J→ℕ))ᶜ := rfl
  rw [hh,hEq]
  exact measure_iUnion_null fun i => h0 i i.2

theorem gridLabelGeneral_interval (x : X) (j : J) :
    {u | gridLabelGeneral p hp (x,u)=j} =ᵐ[uniformReal]
      Ioc (gridCumulative (gridEncodedProb p) (Encodable.encode j) x)
        (gridCumulative (gridEncodedProb p) (Encodable.encode j+1) x) := by
  filter_upwards [gridGeneral_valid p hp x,ae_uniformReal_between] with u hu hU
  apply propext
  rw [← gridLabel_eq_iff (gridEncodedProb p) (gridEncodedProb_sum p hp) hU (Encodable.encode j)]
  obtain ⟨a,ha⟩ := hu
  unfold gridLabelGeneral gridDecode
  rw [← ha,Encodable.decode₂_encode]
  simp [Encodable.encode_injective.eq_iff]

theorem gridLabelGeneral_uniform (x : X) (j : J) :
    uniformReal {u | gridLabelGeneral p hp (x,u)=j}=p j x := by
  have hEQ : {u | gridLabelGeneral p hp (x,u)=j} =ᵐ[uniformReal]
      {u | gridLabel (gridEncodedProb p) (gridEncodedProb_sum p hp) (x,u)=Encodable.encode j} := by
    apply (gridLabelGeneral_interval p hp x j).trans
    have e : {u | gridLabel (gridEncodedProb p) (gridEncodedProb_sum p hp) (x,u)=Encodable.encode j}
        =ᵐ[uniformReal] Ioc (gridCumulative (gridEncodedProb p) (Encodable.encode j) x)
        (gridCumulative (gridEncodedProb p) (Encodable.encode j+1) x) :=
      ae_uniformReal_between.mono (fun u hu => propext (gridLabel_eq_iff
        (gridEncodedProb p) (gridEncodedProb_sum p hp) (x:=x) (u:=u) hu (Encodable.encode j)))
    exact e.symm
  rw [measure_congr hEQ,gridLabel_uniform]
  simp [gridEncodedProb,Encodable.decode₂_encode]

theorem gridLabelGeneral_fiber_measurable (hm : ∀ j, Measurable (p j)) (j : J) :
    MeasurableSet {z : X×ℝ | gridLabelGeneral p hp z=j} := by
  let q := gridLabel (gridEncodedProb p) (gridEncodedProb_sum p hp)
  have hq : Measurable q := gridLabel_measurable _ _ (gridEncodedProb_measurable p hm)
  have he : {z : X×ℝ | gridLabelGeneral p hp z=j} =
      ⋃ (i : ℕ) (_ : gridDecode i=j), {z | q z=i} := by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion]
    exact ⟨fun hz => ⟨q z,hz,rfl⟩,fun ⟨i,hi,hz⟩ => by
      change gridDecode (q z)=j
      rw [hz]
      exact hi⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hq (measurableSet_singleton i)

variable (n : ℕ) [NeZero n]

def gridNoise := (graphicUniformIndex n).prod uniformReal

instance instGridNoiseProbability : IsProbabilityMeasure (gridNoise n) := by
  unfold gridNoise
  infer_instance

def gridTuple (z : X×(Fin n×ℝ)) (i : Fin n) : J :=
    gridLabelGeneral p hp (z.1,graphicRotatedPoint i z.2)

theorem gridTuple_slotLaw (hm : ∀ j, Measurable (p j)) (x : X) (s : Fin n) (j : J) :
    gridNoise n {q | gridTuple p hp n (x,q) s=j}=p j x := by
  let E := {u | gridLabelGeneral p hp (x,u)=j}
  have hE : MeasurableSet E := measurable_prodMk_left (gridLabelGeneral_fiber_measurable p hp hm j)
  have hR := graphicRotatedPoint_preserving n s
  change gridNoise n ((graphicRotatedPoint s) ⁻¹' E)=p j x
  rw [← Measure.map_apply hR.measurable hE,gridNoise,hR.map_eq]
  exact gridLabelGeneral_uniform p hp x j

theorem gridTuple_slotFiber (hm : ∀ j, Measurable (p j)) (s : Fin n) (j : J) :
    MeasurableSet {z : X×(Fin n×ℝ) | gridTuple p hp n z s=j} := by
  let f := fun z : X×(Fin n×ℝ) => (z.1,graphicRotatedPoint s z.2)
  have hF : Measurable f := measurable_fst.prodMk ((graphicRotatedPoint_preserving n s).measurable.comp measurable_snd)
  exact hF (gridLabelGeneral_fiber_measurable p hp hm j)

theorem gridTuple_count_bracket (x : X) (j : J) :
    ∀ᵐ q ∂gridNoise n,
      (Finset.univ.filter (fun s : Fin n => gridTuple p hp n (x,q) s=j)).card =
        graphBudgetFloor n (p j x).toReal ∨
      (Finset.univ.filter (fun s : Fin n => gridTuple p hp n (x,q) s=j)).card =
        graphBudgetFloor n (p j x).toReal+1 := by
  let e := Encodable.encode j
  let l := gridCumulative (gridEncodedProb p) e x
  let r := gridCumulative (gridEncodedProb p) (e+1) x
  have H (i : Fin n) : ∀ᵐ q ∂gridNoise n, (gridTuple p hp n (x,q) i=j) ↔ graphicRotatedPoint i q∈Ioc l r :=
    ((graphicRotatedPoint_preserving n i).quasiMeasurePreserving.ae
      (gridLabelGeneral_interval p hp x j)).mono (fun _ he => Iff.of_eq he)
  have hSnd : MeasurePreserving (Prod.snd : Fin n×ℝ→ℝ) (gridNoise n) uniformReal := by
    refine ⟨measurable_snd,?_⟩
    unfold gridNoise
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  filter_upwards [ae_all_iff.mpr H,hSnd.quasiMeasurePreserving.ae ae_uniformReal_between] with q hq hu
  have hF : Finset.univ.filter (fun s : Fin n => gridTuple p hp n (x,q) s=j) =
      Finset.univ.filter (fun s : Fin n => stratifiedPoint q.2 (q.1+s)∈Ioc l r) := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change (gridTuple p hp n (x,q) s=j) ↔ graphicRotatedPoint s q∈Ioc l r
    exact hq s
  rw [hF,count_shifted_strata]
  have hl : 0≤l := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hr := gridCumulative_le_one _ (gridEncodedProb_sum p hp) (e+1) x
  have hlr := gridCumulative_mono (gridEncodedProb p) x (Nat.le_succ e)
  have hdiff : r-l=(p j x).toReal := by
    dsimp only [r,l,gridCumulative]
    rw [Finset.sum_range_succ,add_sub_cancel_left]
    simp [e,gridEncodedProb,Encodable.decode₂_encode]
  rw [← hdiff]
  exact stratifiedIntervalCount_bracket n (Nat.pos_of_ne_zero (NeZero.ne n)) hu hl hlr hr

#print axioms gridTuple_slotFiber
#print axioms gridTuple_count_bracket
end EncodeGrid
section RandomCountGrid
variable {A : Type*} [MeasurableSpace A]
variable {V : Type*} [Encodable V] [Nonempty V] [DecidableEq V]
variable (p : V→A→ℝ≥0∞) (hp : ∀ x, (∑' j, p j x)=1) (hm : ∀ j, Measurable (p j))
variable (N : ℕ) [NeZero N]

local instance gridJSpace : MeasurableSpace V := ⊤
local instance gridJSingleton : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
local instance gridCNSpace : MeasurableSpace (CountVector V N) := ⊤
local instance gridCNSingleton : MeasurableSingletonClass (CountVector V N) := ⟨fun _ => trivial⟩

def gridCountWeight (k : CountVector V N) (x : A) : ℝ≥0∞ :=
    gridNoise N {q | tupleCount (gridTuple p hp N (x,q))=k}

include hm in
theorem gridCountWeight_measurable (k : CountVector V N) : Measurable (gridCountWeight p hp N k) := by
  let E := {z : A×(Fin N×ℝ) | tupleCount (gridTuple p hp N z)=k}
  have hTuple (t : Fin N→V) : MeasurableSet {z : A×(Fin N×ℝ) | gridTuple p hp N z=t} := by
    rw [show {z : A×(Fin N×ℝ) | gridTuple p hp N z=t} =
        ⋂ i, {z | gridTuple p hp N z i=t i} by ext z; simp [funext_iff]]
    exact MeasurableSet.iInter fun i => gridTuple_slotFiber p hp N hm i (t i)
  have he : E = ⋃ (t : Fin N→V) (_ : tupleCount t=k), {z | gridTuple p hp N z=t} := by
    ext z
    simp only [E,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨a,h,ha⟩ => ha ▸ h⟩
  have mE : MeasurableSet E := he.symm ▸ (MeasurableSet.iUnion fun t =>
    MeasurableSet.iUnion fun _ => hTuple t)
  exact measurable_measure_prodMk_left mE

include hm in
theorem gridCountWeight_expect (x : A) (w : CountVector V N→ℝ≥0∞) :
    (∑' k, gridCountWeight p hp N k x * w k) =
      ∫⁻ q, w (tupleCount (gridTuple p hp N (x,q))) ∂gridNoise N := by
  let v := fun q => tupleCount (gridTuple p hp N (x,q))
  have mSingle (k : CountVector V N) : MeasurableSet (v ⁻¹' {k}) := by
    have ht (t : Fin N→V) : MeasurableSet {q | gridTuple p hp N (x,q)=t} := by
      rw [show {q | gridTuple p hp N (x,q)=t} = ⋂ i, {q | gridTuple p hp N (x,q) i=t i} by
        ext q; simp [funext_iff]]
      exact MeasurableSet.iInter fun i => measurable_prodMk_left (gridTuple_slotFiber p hp N hm i (t i))
    have he : v ⁻¹' {k} = ⋃ (t : Fin N→V) (_ : tupleCount t=k), {q | gridTuple p hp N (x,q)=t} := by
      ext z
      simp only [v,mem_ofPred_eq,mem_preimage,mem_singleton_iff,mem_iUnion]
      exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨a,h,ha⟩ => ha ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ => ht t
  have mv : Measurable v := by
    intro S hS
    rw [show v ⁻¹' S = ⋃ i : S, v ⁻¹' {i.val} by ext x; simp]
    exact MeasurableSet.iUnion fun i => mSingle i.val
  rw [← lintegral_map (measurable_of_countable w) mv,lintegral_countable']
  apply tsum_congr
  intro k
  rw [Measure.map_apply mv (measurableSet_singleton k),mul_comm]
  rfl

include hm in
theorem gridCountWeight_sum (x : A) : (∑' k, gridCountWeight p hp N k x)=1 := by
  simpa [gridNoise] using gridCountWeight_expect p hp hm N x (fun _ => 1)

include hm in
theorem gridCountWeight_marginal (x : A) (j : V) :
    (∑' k, gridCountWeight p hp N k x * ((k.val j:ℝ≥0∞)/(N:ℝ≥0∞)))=p j x := by
  rw [gridCountWeight_expect p hp hm N x]
  have he (q : Fin N×ℝ) : (((tupleCount (gridTuple p hp N (x,q))).val j:ℕ):ℝ≥0∞)/(N:ℝ≥0∞) =
      (N:ℝ≥0∞)⁻¹*∑ s : Fin N, {q | gridTuple p hp N (x,q) s=j}.indicator (fun _ => (1:ℝ≥0∞)) q := by
    rw [tupleCount_apply,Nat.cast_sum,div_eq_mul_inv,mul_comm _ ((N:ℝ≥0∞)⁻¹)]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by by_cases h : gridTuple p hp N (x,q) s=j <;> simp [h]
  have hM (s : Fin N) : MeasurableSet {q | gridTuple p hp N (x,q) s=j} :=
    measurable_prodMk_left (gridTuple_slotFiber p hp N hm s j)
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))),
    lintegral_finsetSum _ (fun s _ => measurable_const.indicator (hM s))]
  simp_rw [lintegral_indicator (hM _),lintegral_const,one_mul,Measure.restrict_apply_univ,
    gridTuple_slotLaw p hp N hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N),one_mul]

include hm in
theorem gridCountWeight_column_overlap (x : A) (j : V) :
    (∑' k, gridCountWeight p hp N k x * min (p j x) ((k.val j:ℝ≥0∞)/(N:ℝ≥0∞))).toReal =
      (p j x).toReal-graphAtomDeficit N (p j x).toReal/N := by
  rw [gridCountWeight_expect p hp hm N x]
  let T := fun i q => gridTuple p hp N (x,q) i
  have mT (i : Fin N) : Measurable (T i) := by
    intro S hS
    rw [show T i ⁻¹' S = ⋃ a : S, (T i) ⁻¹' {a.val} by ext x; simp]
    exact MeasurableSet.iUnion fun a => measurable_prodMk_left (gridTuple_slotFiber p hp N hm i a.val)
  let i₀ : Fin N := ⟨0,Nat.pos_of_ne_zero (NeZero.ne N)⟩
  let ν := (gridNoise N).map (T i₀)
  have _ : IsProbabilityMeasure ν := ⟨by rw [show ν=(gridNoise N).map (T i₀) from rfl,
    Measure.map_apply (mT i₀) MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hν (a : V) : ν {a}=p a x := (Measure.map_apply (mT i₀) (measurableSet_singleton a)).trans
    (gridTuple_slotLaw p hp N hm x i₀ a)
  have hT (i : Fin N) : MeasurePreserving (T i) (gridNoise N) ν := by
    refine ⟨mT i,Measure.ext_of_singleton fun a => ?_⟩
    rw [Measure.map_apply (mT i) (measurableSet_singleton a),hν]
    exact gridTuple_slotLaw p hp N hm x i a
  have hB := gridTuple_count_bracket p hp N x j
  have hBr : ∀ᵐ q ∂gridNoise N,
      graphBudgetCount T q j=graphBudgetFloor N (ν.real {j}) ∨
      graphBudgetCount T q j=graphBudgetFloor N (ν.real {j})+1 := by
    simpa only [graphBudgetCount,T,measureReal_def,hν] using hB
  have e := (graphAtomOverlap_chord (gridNoise N) ν T hT j).2 hBr
  have hEq (q : Fin N×ℝ) : (tupleCount (gridTuple p hp N (x,q))).val j=graphBudgetCount T q j := by
    rw [tupleCount_apply]
    simp only [graphBudgetCount,T,Finset.sum_boole,Nat.cast_id]
  have hFin : p j x ≠ ∞ := ENNReal.ne_top_of_tsum_ne_top ((hp x).trans_ne ENNReal.one_ne_top) j
  have heq (q : Fin N×ℝ) : ((↑((tupleCount (gridTuple p hp N (x,q))).val j) : ℝ≥0∞)/N) =
      graphCountDensity T j q := by rw [hEq,graphCountDensity,div_eq_mul_inv,mul_comm]
  simp_rw [heq]
  rw [← integral_toReal ((measurable_const.min (graphCountDensity_measurable T mT j))).aemeasurable
    (ae_of_all _ fun q => (min_le_left _ _).trans_lt hFin.lt_top)]
  have e' : ((p j x).toReal - graphAtomDeficit N (p j x).toReal/N) =
      ν.real {j} - graphAtomDeficit N (ν.real {j})/N := by simp [measureReal_def,hν]
  rw [e']
  refine (integral_congr_ae (ae_of_all _ fun q => ?_)).trans e
  change (min (p j x) (graphCountDensity T j q)).toReal =
      min (ν.real {j}) ((graphBudgetCount T q j:ℝ)/N)
  rw [ENNReal.toReal_min hFin (graphCountDensity_ne_top _ _ _),graphCountDensity_toReal,measureReal_def,hν]

#print axioms gridCountWeight_sum
#print axioms gridCountWeight_marginal
#print axioms gridCountWeight_column_overlap
end RandomCountGrid

section UpperFormula
open ProbabilityTheory
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.IndependentGraphBudget
variable {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    [StandardBorelSpace Y'] [Nonempty Y']
variable (π : Measure (X'×Y')) [IsProbabilityMeasure π]
variable (N : ℕ) [NeZero N]

local instance upAtomsCountable : Countable (graphMassAtom π.snd) := graphMassAtom_countable π.snd
local instance upLabelsCountable : Countable (GraphLabels π) :=
  inferInstanceAs (Countable (Option (graphMassAtom π.snd)))
local instance upLabelsEnc : Encodable (GraphLabels π) := Encodable.ofCountable _
local instance upLabelsDec : DecidableEq (GraphLabels π) := Classical.decEq _

def graphRowLabelProb (j : GraphLabels π) (x : X') :=
    stdCondKernel π x (atomicLabel π.snd ⁻¹' {j})

theorem graphRowLabel_event (j : GraphLabels π) : MeasurableSet (atomicLabel π.snd ⁻¹' {j}) := by
  cases j with
  | none =>
    rw [(atomicLabel_fibers π.snd).2]
    exact (Set.countable_coe_iff.mp (graphMassAtom_countable π.snd)).measurableSet.compl
  | some a => rw [(atomicLabel_fibers π.snd).1]; exact measurableSet_singleton _

theorem graphRowLabel_sum (x : X') : ∑' j, graphRowLabelProb π j x=1 := by
  unfold graphRowLabelProb
  rw [← measure_iUnion (fun a b hab => (disjoint_singleton.mpr hab).preimage _) (graphRowLabel_event π)]
  have h : (⋃ j : GraphLabels π, atomicLabel π.snd ⁻¹' {j})=univ := by ext x; simp
  rw [h,measure_univ]

theorem graphRowLabel_measurable (j : GraphLabels π) : Measurable (graphRowLabelProb π j) :=
  (stdCondKernel π).measurable_coe (graphRowLabel_event π j)

theorem graphRowLabel_mean (j : GraphLabels π) :
    (∫⁻ x, graphRowLabelProb π j x ∂π.fst)=graphLabelQuota π j := by
  let E := atomicLabel π.snd ⁻¹' {j}
  have h := Measure.compProd_apply_prod (μ := π.fst) (κ := stdCondKernel π)
    (s:=univ) MeasurableSet.univ (graphRowLabel_event π j)
  rw [← conditionalStandard_compProd π,setLIntegral_univ,univ_prod] at h
  rw [show graphRowLabelProb π j = (fun x => stdCondKernel π x E) from rfl,←h,
    ← Measure.snd_apply (graphRowLabel_event π j)]
  cases j with
  | none => simp [(atomicLabel_fibers π.snd).2,graphLabelQuota]
  | some a => simp [(atomicLabel_fibers π.snd).1,graphLabelQuota]

theorem graphRowLabel_atom (a : graphMassAtom π.snd) (x : X') :
    graphRowLabelProb π (some a) x = stdCondKernel π x {a.val} := by
  unfold graphRowLabelProb
  rw [(atomicLabel_fibers π.snd).1]

def graphGridCandidate :=
    gridCountWeight (graphRowLabelProb π) (graphRowLabel_sum π) N

theorem graphGridCandidate_feasible :
    CountProb π.fst (graphLabelQuota π) (graphGridCandidate π N) := by
  refine ⟨gridCountWeight_measurable _ _ (graphRowLabel_measurable π) _,gridCountWeight_sum _ _
    (graphRowLabel_measurable π) N,fun j => ?_⟩
  simp_rw [graphGridCandidate,gridCountWeight_marginal _ _ (graphRowLabel_measurable π)]
  exact graphRowLabel_mean π j

def graphGridAtom (a : graphMassAtom π.snd) (x : X') :=
    ∑' k, graphGridCandidate π N k x * min (graphRowLabelProb π (some a) x)
      ((k.val (some a):ℝ≥0∞)/(N:ℝ≥0∞))

def graphGridLoss (a : graphMassAtom π.snd) (x : X') :=
    ENNReal.ofReal (graphAtomDeficit N ((stdCondKernel π x).real {a.val})/(N:ℝ))

theorem graphGridAtom_le (a : graphMassAtom π.snd) (x : X') :
    graphGridAtom π N a x≤graphRowLabelProb π (some a) x := by
  unfold graphGridAtom
  calc
    _ ≤ ∑' k, graphGridCandidate π N k x * graphRowLabelProb π (some a) x :=
      ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (min_le_left _ _) _
    _ = _ := by rw [ENNReal.tsum_mul_right,(graphGridCandidate_feasible π N).2.1 x,one_mul]

theorem graphGridAtom_measurable (a : graphMassAtom π.snd) :
    Measurable (graphGridAtom π N a) :=
  Measurable.tsum (fun k => ((graphGridCandidate_feasible π N).1 k).mul
    ((graphRowLabel_measurable π (some a)).min measurable_const))

theorem graphGridAtom_plus_loss (a : graphMassAtom π.snd) (x : X') :
    graphGridAtom π N a x+graphGridLoss π N a x=graphRowLabelProb π (some a) x := by
  have hB := graphGridAtom_le π N a x
  have hn : graphRowLabelProb π (some a) x ≠ ∞ := measure_ne_top _ _
  have hd : 0≤graphAtomDeficit N ((stdCondKernel π x).real {a.val})/(N:ℝ) :=
    div_nonneg (graphAtomDeficit_bounds measureReal_nonneg).1 (Nat.cast_nonneg _)
  have hr := gridCountWeight_column_overlap (graphRowLabelProb π) (graphRowLabel_sum π)
    (graphRowLabel_measurable π) N x (some a)
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top hn hB,
    ENNReal.ofReal_ne_top⟩) hn).mp
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hn hB) ENNReal.ofReal_ne_top]
  rw [ENNReal.toReal_ofReal hd]
  change (graphGridAtom π N a x).toReal =
    (graphRowLabelProb π (some a) x).toReal - graphAtomDeficit N
      ((graphRowLabelProb π (some a) x).toReal)/(N:ℝ) at hr
  have he : (graphRowLabelProb π (some a) x).toReal=(stdCondKernel π x).real {a.val} :=
    congrArg ENNReal.toReal (graphRowLabel_atom π a x)
  rw [← he]
  linarith

theorem graphGridLoss_measurable (a : graphMassAtom π.snd) :
    Measurable (graphGridLoss π N a) := by
  have H (x : X') : graphGridLoss π N a x=graphRowLabelProb π (some a) x - graphGridAtom π N a x := by
    rw [← graphGridAtom_plus_loss π N a x,ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top
      (measure_ne_top _ _) (graphGridAtom_le π N a x))]
  exact (show graphGridLoss π N a = _ from funext H) ▸
    (graphRowLabel_measurable π (some a)).sub (graphGridAtom_measurable π N a)

theorem graphGridAtom_exchange (x : X') :
    (∑' k, graphGridCandidate π N k x * graphCountPayoff π k x) =
      ∑' a : graphMassAtom π.snd, graphGridAtom π N a x := by
  unfold graphCountPayoff graphGridAtom
  simp_rw [← ENNReal.tsum_mul_left,graphRowLabel_atom]
  exact ENNReal.tsum_comm

theorem graphRowLabel_atomSum_le (x : X') :
    (∑' a : graphMassAtom π.snd, graphRowLabelProb π (some a) x)≤1 := by
  exact (ENNReal.tsum_comp_le_tsum_of_injective
    (Option.some_injective (graphMassAtom π.snd)) (fun j => graphRowLabelProb π j x)).trans_eq (graphRowLabel_sum π x)

theorem graphGridCandidate_printed_score :
    1-ProbScore π.fst (graphCountPayoff π) (graphGridCandidate π N)=
      π.snd.real {y | π.snd {y}≠0}ᶜ +
        (1/(N:ℝ)) * (∫ x, ∑' a : graphMassAtom π.snd,
          graphAtomDeficit N ((stdCondKernel π x).real {a.val}) ∂π.fst) := by
  let A := {y : Y' | π.snd {y}≠0}
  let Q := fun x => ∑' a : graphMassAtom π.snd, graphGridAtom π N a x
  let D := fun x => ∑' a : graphMassAtom π.snd, graphGridLoss π N a x
  let P := fun x => ∑' a : graphMassAtom π.snd, graphRowLabelProb π (some a) x
  have hAD (x : X') : Q x+D x=P x := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr (fun a => graphGridAtom_plus_loss π N a x)
  have hP : (∫⁻ x, P x ∂π.fst) = π.snd A := by
    rw [show (∫⁻ x, P x ∂π.fst) = ∑' a : graphMassAtom π.snd, ∫⁻ x,
      graphRowLabelProb π (some a) x ∂π.fst from lintegral_tsum (fun a => (graphRowLabel_measurable π _).aemeasurable)]
    have hA : (⋃ a : graphMassAtom π.snd, ({a.val}:Set Y'))=A := by
      ext y
      simp only [mem_iUnion,mem_singleton_iff]
      exact ⟨fun ⟨a,ha⟩ => ha ▸ a.2,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
    simp only [graphRowLabel_mean,graphLabelQuota]
    exact (measure_iUnion (fun a b hab => disjoint_singleton.mpr (fun h => hab (Subtype.ext h)))
      (fun _ => measurableSet_singleton _)).symm.trans (congrArg π.snd hA)
  have mQ : Measurable Q := Measurable.tsum (graphGridAtom_measurable π N)
  have mD : Measurable D := Measurable.tsum (graphGridLoss_measurable π N)
  have hQD : (∫⁻ x, Q x ∂π.fst) + (∫⁻ x, D x ∂π.fst) + π.snd Aᶜ = 1 := by
    have ma : MeasurableSet A := (Set.countable_coe_iff.mp (graphMassAtom_countable π.snd)).measurableSet
    rw [← lintegral_add_left mQ (f := Q),lintegral_congr hAD,hP,
      measure_add_measure_compl ma,measure_univ]
  have hD (x : X') : D x≤1 := ((le_add_self : D x≤Q x+D x).trans_eq (hAD x)).trans
    (graphRowLabel_atomSum_le π x)
  have hF (x : X') : (D x).toReal=(1/(N:ℝ)) * ∑' a : graphMassAtom π.snd,
      graphAtomDeficit N ((stdCondKernel π x).real {a.val}) := by
    change (∑' a : graphMassAtom π.snd, ENNReal.ofReal
      (graphAtomDeficit N ((stdCondKernel π x).real {a.val})/(N:ℝ))).toReal = _
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg ((graphAtomDeficit_bounds measureReal_nonneg).1) (Nat.cast_nonneg N))]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro a
    ring
  have hRight : (∫⁻ x, D x ∂π.fst).toReal=
      (1/(N:ℝ)) * (∫ x, ∑' a : graphMassAtom π.snd, graphAtomDeficit N ((stdCondKernel π x).real {a.val}) ∂π.fst) := by
    rw [← integral_toReal mD.aemeasurable (ae_of_all _ fun x => (hD x).trans_lt ENNReal.one_lt_top)]
    simp_rw [hF]
    rw [integral_const_mul]
  have hR := congrArg ENNReal.toReal hQD
  have hQfin : (∫⁻ x, Q x ∂π.fst) ≠ ∞ := by
    exact ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞)≠∞) ((le_self_add.trans le_self_add).trans_eq hQD)
  have hDfin : (∫⁻ x, D x ∂π.fst) ≠ ∞ :=
    (le_trans (lintegral_mono hD) (by simp : (∫⁻ _x, (1:ℝ≥0∞) ∂π.fst)≤1)).trans_lt ENNReal.one_lt_top |>.ne
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hQfin,hDfin⟩) (measure_ne_top _ _),
    ENNReal.toReal_add hQfin hDfin,hRight,ENNReal.toReal_one] at hR
  unfold ProbScore
  simp_rw [graphGridAtom_exchange]
  change 1-(∫⁻ x, Q x ∂π.fst).toReal = _
  change _ + _ + π.snd.real Aᶜ = _ at hR
  linarith

#print axioms graphGridCandidate_printed_score
end UpperFormula

section BudgetLimit
open ProbabilityTheory
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.IndependentGraphBudget
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y]
variable (π : Measure (X×Y)) [IsProbabilityMeasure π] [NullSingletonClass π.fst]
variable (hRow : ∀ᵐ x ∂π.fst, ∀ y, π.snd {y}=0 → stdCondKernel π x {y}=0)

local instance limitAtomsCountable : Countable (graphMassAtom π.snd) := graphMassAtom_countable π.snd
local instance limitLabelDec : DecidableEq (GraphLabels π) := Classical.decEq _

def graphBudgetMinimum (N : ℕ) : ℝ :=
    sInf {d | ∃ T : Fin N→X→Y, (∀ j,MeasurePreserving (T j) π.fst π.snd) ∧
      graphBudgetTV π (graphBudgetAverage π.fst T)=d}

def graphBudgetDefect (N : ℕ) : ℝ≥0∞ :=
    ∫⁻ x, ∑' a : graphMassAtom π.snd, graphGridLoss π N a x ∂π.fst

theorem graphLabelAtom_partition :
    ∑' a : graphMassAtom π.snd, π.snd {a.val}=π.snd {y | π.snd {y}≠0} := by
  have H : (⋃ a : graphMassAtom π.snd, ({a.val}:Set Y))={y | π.snd {y}≠0} := by
    ext y
    simp only [mem_iUnion,mem_singleton_iff,mem_ofPred_eq]
    exact ⟨fun ⟨a,ha⟩ => ha ▸ a.2,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
  rw [← H,measure_iUnion
    (fun a b h => disjoint_singleton.mpr (fun h' => h (Subtype.ext h')))
    (fun _ => measurableSet_singleton _)]

theorem graphBudgetDefect_le_one (N : ℕ) [NeZero N] :
    graphBudgetDefect π N ≤ 1 := by
  have h (a : graphMassAtom π.snd) (x : X) :
      graphGridLoss π N a x≤graphRowLabelProb π (some a) x := by
    rw [← graphGridAtom_plus_loss π N a x]
    exact le_add_self
  have hp (x : X) : (∑' a : graphMassAtom π.snd, graphGridLoss π N a x)≤1 :=
    (ENNReal.tsum_le_tsum (fun a => h a x)).trans (graphRowLabel_atomSum_le π x)
  exact (lintegral_mono hp).trans_eq (by simp)

theorem graphGridLoss_small (N : ℕ) (a : graphMassAtom π.snd) (x : X) :
    graphGridLoss π N a x ≤ ENNReal.ofReal ((1:ℝ)/N) := by
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have h := graphBudgetFraction_bounds (n:=N) (show 0≤(stdCondKernel π x).real {a.val} from measureReal_nonneg)
  unfold graphAtomDeficit
  nlinarith [mul_self_nonneg (graphBudgetFraction N ((stdCondKernel π x).real {a.val}))]

theorem graphBudgetDefect_tail (N : ℕ) [NeZero N]
    (F : Finset (graphMassAtom π.snd)) :
    graphBudgetDefect π N ≤ ENNReal.ofReal ((F.card:ℝ)/N) +
      ∑' a : ↑((F : Set (graphMassAtom π.snd))ᶜ), π.snd {a.val.val} := by
  have hp (a : graphMassAtom π.snd) : (∫⁻ x, graphGridLoss π N a x ∂π.fst) ≤ π.snd {a.val} := by
    refine (lintegral_mono (fun x => ?_)).trans_eq (graphRowLabel_mean π (some a))
    rw [← graphGridAtom_plus_loss π N a x]
    exact le_add_self
  unfold graphBudgetDefect
  rw [lintegral_tsum (fun a => (graphGridLoss_measurable π N a).aemeasurable),
    ← ENNReal.sum_add_tsum_compl F]
  refine add_le_add ?_ (ENNReal.tsum_le_tsum fun a => hp a)
  calc
    _ ≤ ∑ _i∈F, ENNReal.ofReal ((1:ℝ)/N) := Finset.sum_le_sum fun a _ =>
      (lintegral_mono (graphGridLoss_small π N a)).trans_eq (by simp)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card),mul_one_div]

theorem graphBudgetDefect_tendsto :
    Tendsto (graphBudgetDefect π) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  let f := fun a : graphMassAtom π.snd => π.snd {a.val}
  have hf : (∑' a, f a) ≠ ∞ := (graphLabelAtom_partition π).trans_ne (measure_ne_top _ _)
  let δ := min (η/2) 1
  have hd : 0<δ := lt_min (ENNReal.div_pos hη.ne' (by simp)) zero_lt_one
  have hdt : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  obtain ⟨F,hF⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero (f := f) hf).eventually_lt_const hd).exists
  have hd' : 0 < δ.toReal := ENNReal.toReal_pos hd.ne' hdt
  have hInv : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun n : ℕ => (F.card:ℝ)/n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (F.card:ℝ))).mul hInv
  filter_upwards [eventually_ge_atTop (1:ℕ),hN.eventually_lt_const hd'] with m hm hSmall
  let _ : NeZero m := ⟨(lt_of_lt_of_le zero_lt_one hm).ne'⟩
  have H : ENNReal.ofReal ((F.card:ℝ)/m) ≤ δ := by
    rw [← ENNReal.ofReal_toReal hdt]
    exact ENNReal.ofReal_le_ofReal hSmall.le
  have hSum : δ+δ ≤ η := by
    calc
      _ ≤ η/2 + η/2 := add_le_add (min_le_left _ _) (min_le_left _ _)
      _ = η := by rw [← two_mul,div_eq_mul_inv,← mul_assoc,mul_comm 2 η,mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by simp),mul_one]
  exact (graphBudgetDefect_tail π m F).trans ((add_le_add H hF.le).trans hSum)

theorem graphBudgetDefect_real_formula (N : ℕ) [NeZero N] :
    (graphBudgetDefect π N).toReal = (1/(N:ℝ)) * (∫ x,
      ∑' a : graphMassAtom π.snd, graphAtomDeficit N ((stdCondKernel π x).real {a.val}) ∂π.fst) := by
  let D := fun x => ∑' a : graphMassAtom π.snd, graphGridLoss π N a x
  have hFin (x : X) : D x ≠ ∞ := by
    have h (a : graphMassAtom π.snd) :
        graphGridLoss π N a x ≤ graphRowLabelProb π (some a) x := by
      rw [← graphGridAtom_plus_loss π N a x]; exact le_add_self
    exact ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.tsum_le_tsum h).trans (graphRowLabel_atomSum_le π x))
  have mD : Measurable D := Measurable.tsum (graphGridLoss_measurable π N)
  have hF (x : X) : (D x).toReal=(1/(N:ℝ)) * ∑' a : graphMassAtom π.snd,
      graphAtomDeficit N ((stdCondKernel π x).real {a.val}) := by
    change (∑' a : graphMassAtom π.snd, ENNReal.ofReal
      (graphAtomDeficit N ((stdCondKernel π x).real {a.val})/(N:ℝ))).toReal = _
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg ((graphAtomDeficit_bounds measureReal_nonneg).1) (Nat.cast_nonneg N))]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro a
    ring
  change (∫⁻ x, D x ∂π.fst).toReal = _
  rw [← integral_toReal mD.aemeasurable (ae_of_all _ fun x => (hFin x).lt_top)]
  simp_rw [hF]
  rw [integral_const_mul]

theorem graphBudgetTV_beta_le {N : ℕ} [NeZero N]
    (T : Fin N→X→Y) (hT : ∀ i, Measurable (T i))
    (hRow : ∀ᵐ x ∂π.fst, ∀ y, π.snd {y}=0 → stdCondKernel π x {y}=0) :
    π.snd.real {y | π.snd {y}≠0}ᶜ ≤ graphBudgetTV π (graphBudgetAverage π.fst T) := by
  let K := stdCondKernel π
  rw [graphTV_of_actual_joining_under_row_atoms π hRow T hT]
  have ht (a : graphMassAtom π.snd) :
      graphConditionalAtomOverlap π.fst K T a.val≤π.snd.real {a.val} := by
    have mF : Measurable (fun x => (K x).real {a.val}) :=
      ((stdCondKernel π).measurable_coe (measurableSet_singleton a.val)).ennreal_toReal
    have hF : Integrable (fun x => (K x).real {a.val}) π.fst :=
      Integrable.of_bound mF.aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have mC : Measurable (fun x => (graphCountDensity T a.val x).toReal) :=
      (graphCountDensity_measurable T hT a.val).ennreal_toReal
    have hM : Integrable (fun x => min ((K x).real {a.val}) ((graphCountDensity T a.val x).toReal)) π.fst :=
      Integrable.of_bound (mF.min mC).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (le_min measureReal_nonneg ENNReal.toReal_nonneg)]
        exact (min_le_left _ _).trans measureReal_le_one)
    have he : (∫ x, (K x).real {a.val} ∂π.fst)=π.snd.real {a.val} := by
      change (∫ x, (stdCondKernel π x {a.val}).toReal ∂π.fst)=_
      rw [integral_toReal (((stdCondKernel π).measurable_coe (measurableSet_singleton a.val))).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)]
      simp_rw [← graphRowLabel_atom π a,graphRowLabel_mean π (some a)]
      rfl
    unfold graphConditionalAtomOverlap
    simp_rw [← graphCountDensity_toReal]
    exact (integral_mono hM hF (fun _ => min_le_left _ _)).trans_eq he
  have hn (a : graphMassAtom π.snd) : 0≤graphConditionalAtomOverlap π.fst K T a.val :=
    integral_nonneg (fun _ => le_min measureReal_nonneg (by positivity))
  obtain ⟨hSum,hMass⟩ := graphMassAtom_measure_decomposition π.snd
  have h := (Summable.of_nonneg_of_le hn ht hSum).tsum_le_tsum ht hSum
  rw [hMass] at h
  linarith

include hRow in
theorem finite_graph_budget_bound_and_minmax (N : ℕ) [NeZero N] :
    ∃ T : Fin N→X→Y, (∀ j, MeasurePreserving (T j) π.fst π.snd) ∧
      ∃ p : CountVector (GraphLabels π) N→X→ℝ≥0∞,
      CountProb π.fst (graphLabelQuota π) p ∧
      graphBudgetMinimum π N = graphBudgetTV π (graphBudgetAverage π.fst T) ∧
      graphBudgetMinimum π N = 1-ProbScore π.fst (graphCountPayoff π) p ∧
      (∀ p' : CountVector (GraphLabels π) N→X→ℝ≥0∞, CountProb π.fst (graphLabelQuota π) p' →
        ProbScore π.fst (graphCountPayoff π) p' ≤ ProbScore π.fst (graphCountPayoff π) p) ∧
      graphBudgetMinimum π N ≤ π.snd.real {y | π.snd {y}≠0}ᶜ +
        (1/(N:ℝ)) * (∫ x, ∑' a : graphMassAtom π.snd,
          graphAtomDeficit N ((stdCondKernel π x).real {a.val}) ∂π.fst) := by
  obtain ⟨T,hT,p,hp,hTV,hMax,hMin⟩ := finite_graph_budget_actual_minmax (n₁ := N) π hRow
  have he : graphBudgetMinimum π N = graphBudgetTV π (graphBudgetAverage π.fst T) := by
    apply IsLeast.csInf_eq
    exact ⟨⟨T,hT,rfl⟩,fun r ⟨T',hT',eq⟩ => eq ▸ hMin T' hT'⟩
  refine ⟨T,hT,p,hp,he,he.trans hTV,hMax,?_⟩
  rw [he,hTV,←graphGridCandidate_printed_score π N]
  exact sub_le_sub_left (hMax _ (graphGridCandidate_feasible π N)) _

include hRow in
theorem finite_graph_budget_limit :
    Tendsto (graphBudgetMinimum π) atTop (𝓝 (π.snd.real {y | π.snd {y}≠0}ᶜ)) := by
  let β := π.snd.real {y | π.snd {y}≠0}ᶜ
  have hh : ∀ᶠ N in atTop, β ≤ graphBudgetMinimum π N ∧
      graphBudgetMinimum π N ≤ β+(graphBudgetDefect π N).toReal := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    let _ : NeZero N := ⟨(lt_of_lt_of_le zero_lt_one hN).ne'⟩
    obtain ⟨T,hT,_,_,hmin,_,_,hu⟩ := finite_graph_budget_bound_and_minmax π hRow N
    exact ⟨hmin.symm ▸ graphBudgetTV_beta_le π T (fun j => (hT j).measurable) hRow,
      by rw [graphBudgetDefect_real_formula]; exact hu⟩
  have hD := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (graphBudgetDefect_tendsto π)
  have hD' : Tendsto (fun N => β+(graphBudgetDefect π N).toReal) atTop (𝓝 β) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x:=β)).add hD
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD'
    (hh.mono (fun _ h => h.1)) (hh.mono (fun _ h => h.2))

#print axioms finite_graph_budget_bound_and_minmax
#print axioms finite_graph_budget_limit
end BudgetLimit

end
end InvariantsUniversality.Transport.CountBudget
public section
open Set Filter Function MeasureTheory Topology
open scoped ENNReal
namespace InvariantsUniversality.Transport.CountBudget
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem normBound_of_compact_output_test {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) (hP : IsCompactOperator P)
    (φ : F→ℝ) (hφ : Continuous φ) (hφ0 : ∀ u≠0, 0<φ u) {ε : ℝ} (hε : 0<ε) :
    ∃ δ>0, ∀ u : E, ‖u‖≤1 → φ (P u)<δ → ‖P u‖<ε := by
  let C := closure (P '' Metric.closedBall 0 1)
  have hC : IsCompact C := (isCompactOperator_iff_isCompact_closure_image_closedBall
    (P.toLinearMap : E →ₗ[ℝ] F) (r := 1) zero_lt_one).mp hP
  let S := C ∩ {z | ε≤‖z‖}
  have hS : IsCompact S := hC.inter_right (isClosed_le continuous_const continuous_norm)
  have hu (u : E) (h : ‖u‖≤1) : P u∈C := subset_closure ⟨u,by simpa [dist_zero_right] using h,rfl⟩
  by_cases hN : S.Nonempty
  · obtain ⟨z,hz,hMin⟩ := hS.exists_isMinOn hN hφ.continuousOn
    have hz' : z≠0 := fun h => hε.not_ge (by simpa [h] using hz.2)
    exact ⟨φ z,hφ0 z hz',fun u hU hlt => lt_of_not_ge (fun h => hlt.not_ge (hMin ⟨hu u hU,h⟩))⟩
  · exact ⟨1,zero_lt_one,fun u hU _ => lt_of_not_ge (fun h => hN ⟨P u,hu u hU,h⟩)⟩

variable (μ : Measure X) [IsProbabilityMeasure μ]

def lpTwoAbsRead (f : Lp ℝ 2 μ) : ℝ := ∫ x, ‖f x‖ ∂μ

lemma lpTwo_integrable (f : Lp ℝ 2 μ) : Integrable f μ :=
  (Lp.memLp f).integrable (by norm_num)

lemma lpTwoAbsRead_le_norm (f : Lp ℝ 2 μ) : lpTwoAbsRead μ f≤‖f‖ := by
  rw [lpTwoAbsRead,integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f),Lp.norm_def,
    ← eLpNorm_one_eq_lintegral_enorm]
  · exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  · exact Lp.aestronglyMeasurable f

lemma lpTwoAbsRead_sub_le (f g : Lp ℝ 2 μ) :
    lpTwoAbsRead μ f-lpTwoAbsRead μ g≤‖f-g‖ := by
  unfold lpTwoAbsRead
  rw [← integral_sub (lpTwo_integrable μ f).norm (lpTwo_integrable μ g).norm]
  refine (integral_mono_ae ((lpTwo_integrable μ f).norm.sub (lpTwo_integrable μ g).norm)
    (lpTwo_integrable μ (f-g)).norm ?_).trans (lpTwoAbsRead_le_norm μ (f-g))
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx]
  exact norm_sub_norm_le _ _

lemma lpTwoAbsRead_continuous : Continuous (lpTwoAbsRead μ) := by
  refine (LipschitzWith.of_dist_le_mul (K:=1) fun f g => ?_).continuous
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  exact abs_le.mpr ⟨by rw [← norm_sub_rev]; linarith [lpTwoAbsRead_sub_le μ g f],
    lpTwoAbsRead_sub_le μ f g⟩

lemma lpTwoAbsRead_pos (f : Lp ℝ 2 μ) (h : f≠0) : 0<lpTwoAbsRead μ f := by
  have hn : 0≤lpTwoAbsRead μ f := integral_nonneg (fun _ => norm_nonneg _)
  refine lt_of_le_of_ne hn fun he => h ?_
  have hz : (fun x => ‖f x‖) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
      (lpTwo_integrable μ f).norm).mp he.symm
  apply Lp.ext
  filter_upwards [hz,Lp.coeFn_zero ℝ 2 μ] with x hx hx'
  simpa only [hx',Pi.zero_apply] using (norm_eq_zero.mp hx)

lemma lpTwoAbsRead_smul (f : Lp ℝ 2 μ) (c : ℝ) :
    lpTwoAbsRead μ (c • f) = ‖c‖ * lpTwoAbsRead μ f := by
  unfold lpTwoAbsRead
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c f] with x hx
  simp [hx,Pi.smul_apply]

#print axioms normBound_of_compact_output_test
#print axioms lpTwoAbsRead_continuous
#print axioms lpTwoAbsRead_pos
section KernelCompact
open ProbabilityTheory
open InvariantsUniversality.Transport.Transfer
open scoped InnerProductSpace
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable (π : Measure (X×Y)) [IsProbabilityMeasure π]

def joiningIndicator {S : Set Y} (hS : MeasurableSet S) : Lp ℝ 2 π.snd :=
    indicatorConstLp 2 hS (measure_ne_top _ _) 1

theorem joiningIndicator_norm_sq {S : Set Y} (hS : MeasurableSet S) :
    ‖joiningIndicator π hS‖^2=(π.snd).real S := by
  unfold joiningIndicator
  rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
  rw [norm_one,one_mul,show (1/(2:ℝ≥0∞).toReal)= (1/2:ℝ) by norm_num,← Real.sqrt_eq_rpow,
    Real.sq_sqrt measureReal_nonneg]

theorem joiningIndicator_kernel_lintegral {S : Set Y} (hS : MeasurableSet S) :
    (∫⁻ x, stdCondKernel π x S ∂π.fst)=π.snd S := by
  have h := Measure.compProd_apply_prod (μ := π.fst) (κ := stdCondKernel π)
    (s:=univ) MeasurableSet.univ hS
  rw [← conditionalStandard_compProd π,setLIntegral_univ] at h
  rw [Measure.snd_apply hS]
  simpa only [univ_prod] using h.symm

variable (P : Lp ℝ 2 π.snd →L[ℝ] Lp ℝ 2 π.fst)
variable (hP : IsCompactOperator P)
variable (hInd : ∀ (S : Set Y) (hS : MeasurableSet S),
    (fun x => P (joiningIndicator π hS) x) =ᵐ[π.fst]
      (fun x => (stdCondKernel π x).real S))

include hInd in
theorem joiningIndicator_L1read {S : Set Y} (hS : MeasurableSet S) :
    lpTwoAbsRead π.fst (P (joiningIndicator π hS))=(π.snd).real S := by
  unfold lpTwoAbsRead
  have he : (∫ x, ‖P (joiningIndicator π hS) x‖ ∂π.fst) =
      ∫ x, (stdCondKernel π x S).toReal ∂π.fst := by
    apply integral_congr_ae
    exact (hInd S hS).mono (fun x hx => by
      change P (joiningIndicator π hS) x = (stdCondKernel π x).real S at hx
      change ‖P (joiningIndicator π hS) x‖ = (stdCondKernel π x S).toReal
      rw [hx,Real.norm_of_nonneg measureReal_nonneg]
      rfl)
  rw [he,integral_toReal ((stdCondKernel π).measurable_coe hS).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _),joiningIndicator_kernel_lintegral π hS]
  rfl

include hInd in
theorem joiningIndicator_L2read {S : Set Y} (hS : MeasurableSet S) :
    ‖P (joiningIndicator π hS)‖^2 = ∫ x, ((stdCondKernel π x).real S)^2 ∂π.fst := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hInd S hS] with x hx
  rw [hx]
  simp [pow_two]

include hP hInd in
theorem compact_joining_indicator_small {ε : ℝ} (hε : 0<ε) :
    ∃ e>0, ∀ (S : Set Y) (hS : MeasurableSet S), (π.snd).real S<e →
      ‖P (joiningIndicator π hS)‖ ≤ ε * ‖joiningIndicator π hS‖ := by
  obtain ⟨d,hd,hD⟩ := normBound_of_compact_output_test P hP (lpTwoAbsRead π.fst)
    (lpTwoAbsRead_continuous π.fst) (lpTwoAbsRead_pos π.fst) hε
  refine ⟨d^2,by positivity,fun S hS hn => ?_⟩
  let f := joiningIndicator π hS
  by_cases hf : f=0
  · change ‖P f‖≤ε*‖f‖
    simp [hf]
  have hF : 0<‖f‖ := norm_pos_iff.mpr hf
  have hSq : ‖f‖^2=(π.snd).real S := joiningIndicator_norm_sq π hS
  have hD' : ‖f‖<d := by nlinarith
  have hSc : ‖‖f‖⁻¹ • f‖≤1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hF.le),inv_mul_cancel₀ hF.ne']
  have hRead : lpTwoAbsRead π.fst (P (‖f‖⁻¹ • f))=‖f‖ := by
    rw [map_smul,lpTwoAbsRead_smul,Real.norm_of_nonneg (inv_nonneg.mpr hF.le)]
    change ‖f‖⁻¹ * lpTwoAbsRead π.fst (P (joiningIndicator π hS))=‖f‖
    rw [joiningIndicator_L1read π P hInd hS,← hSq,pow_two,← mul_assoc,inv_mul_cancel₀ hF.ne',one_mul]
  have h := hD (‖f‖⁻¹ • f) hSc (hRead.trans_lt hD')
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hF.le)] at h
  change ‖P f‖≤ε*‖f‖
  simpa only [mul_comm ‖f‖ ε] using ((inv_mul_lt_iff₀ hF).mp h).le

#print axioms compact_joining_indicator_small
variable [Nonempty X] [StandardBorelSpace X]

def joiningMarkovRepresents : Prop :=
  ∀ f : Lp ℝ 2 π.snd, (fun x => P f x) =ᵐ[π.fst]
    fun x => ∫ y, f y ∂stdCondKernel π x

theorem joiningMarkovRepresents_indicator (h : joiningMarkovRepresents π P) (S : Set Y)
    (hS : MeasurableSet S) :
    (fun x => P (joiningIndicator π hS) x) =ᵐ[π.fst]
      fun x => (stdCondKernel π x).real S := by
  have hA : (fun y => joiningIndicator π hS y) =ᵐ[π.snd] S.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  have hC : ∀ᵐ x ∂π.fst, (fun y => joiningIndicator π hS y) =ᵐ[stdCondKernel π x] S.indicator (fun _ => (1:ℝ)) := by
    obtain ⟨D,hSubset,hD,hBig⟩ := exists_measurable_superset_of_null (ae_iff.1 hA)
    let E := (univ : Set X)×ˢ D
    have h0 : π E=0 := by
      have hF : E=Prod.snd ⁻¹' D := by ext z; simp [E]
      rw [hF,← Measure.snd_apply hD,hBig]
    have hE := conditionalStandard_support π (MeasurableSet.univ.prod hD) h0
    have he (x : X) : Prod.mk x ⁻¹' E = D := by ext y; simp [E]
    filter_upwards [hE] with x hx
    apply ae_iff.mpr
    exact measure_mono_null hSubset ((he x) ▸ hx)
  filter_upwards [h (joiningIndicator π hS),hC] with x hx hx'
  rw [hx,integral_congr_ae hx',integral_indicator hS,integral_const,smul_eq_mul,mul_one,
    measureReal_def,measureReal_def,Measure.restrict_apply_univ]

include hP hInd in
theorem compact_joining_indicator_square_small {ε : ℝ} (hε : 0<ε) :
    ∃ e>0, ∀ (S : Set Y) (_hS : MeasurableSet S), (π.snd).real S<e →
      (∫⁻ x, (stdCondKernel π x S)^2 ∂π.fst) ≤ ENNReal.ofReal (ε^2) * π.snd S := by
  obtain ⟨e,he,hm⟩ := compact_joining_indicator_small π P hP hInd hε
  refine ⟨e,he,fun S hS hsmall => ?_⟩
  let R := fun x => (stdCondKernel π x S)^2
  have hle (x : X) : stdCondKernel π x S≤1 := by
    rw [←measure_univ (μ:=stdCondKernel π x)]
    exact measure_mono (subset_univ _)
  have hRlt : (∫⁻ x, R x ∂π.fst) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono (fun x => pow_le_one₀ bot_le (hle x))).trans_eq (by simp))
  apply (ENNReal.toReal_le_toReal hRlt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg ε)]
  have hL : (∫⁻ x, R x ∂π.fst).toReal=‖P (joiningIndicator π hS)‖^2 := by
    rw [joiningIndicator_L2read π P hInd hS,← integral_toReal
      (((stdCondKernel π).measurable_coe hS).pow_const 2).aemeasurable
      (ae_of_all _ fun _ => ENNReal.pow_lt_top (measure_lt_top _ _))]
    exact integral_congr_ae (ae_of_all _ fun x => ENNReal.toReal_pow _ _)
  rw [hL,← measureReal_def,← joiningIndicator_norm_sq π hS,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hm S hS hsmall) 2

include hP hInd in
theorem compact_joining_rows_actual_atoms :
    ∀ᵐ x ∂π.fst, ∀ y, π.snd {y}=0 → stdCondKernel π x {y}=0 := by
  let D := {y : Y | π.snd {y}=0}
  have hD : MeasurableSet D := by
    have h := (Set.countable_coe_iff.mp (graphMassAtom_countable π.snd)).measurableSet
    have e : D = {y : Y | π.snd {y}≠0}ᶜ := by ext y; simp [D]
    exact e.symm ▸ h.compl
  have _ : NullSingletonClass (π.snd.restrict D) := ⟨fun y => by
    rw [Measure.restrict_apply (measurableSet_singleton y)]
    by_cases hy : y∈D
    · simpa [Set.singleton_inter_of_mem hy] using (show π.snd {y}=0 from hy)
    · rw [Set.singleton_inter_of_notMem hy,measure_empty]⟩
  have hA' := physical_null_singletons_event_atomless (π.snd.restrict D)
  have hA : EventAtomlessOn π.snd D := by
    intro U hU mU hU0
    have he (E : Set Y) (hE : E⊆D) (mE : MeasurableSet E) :
        (π.snd.restrict D) E = π.snd E := by
      rw [Measure.restrict_apply mE,inter_eq_left.mpr hE]
    obtain ⟨V,hV,mV,hVp,hW⟩ := hA' U (subset_univ _) mU ((he U hU mU).symm ▸ hU0)
    exact ⟨V,hV,mV,he V (hV.trans hU) mV ▸ hVp,he (U\V) (sdiff_subset.trans hU)
      (mU.diff mV) ▸ hW⟩
  let ε := fun m : ℕ => ((1/2 : ℝ)^(m+1))
  have hε (m : ℕ) : 0<ε m := by dsimp [ε]; positivity
  have hPartition (m : ℕ) : ∃ (k : ℕ) (C : MeasureCellPartition D (Fin (k+1))),
      ∀ i, (∫⁻ x, (stdCondKernel π x (C.cells i))^2 ∂π.fst) ≤
        ENNReal.ofReal ((ε m)^2)*π.snd (C.cells i) := by
    obtain ⟨e,he,h⟩ := compact_joining_indicator_square_small π P hP hInd (hε m)
    obtain ⟨k,hk⟩ := exists_nat_gt e⁻¹
    let b : ℝ≥0∞ := π.snd D/(↑(k+1):ℝ≥0∞)
    have hK : ((k+1:ℕ):ℝ≥0∞)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hB : ∑ _i : Fin (k+1), b=π.snd D := by
      simp only [b,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv]
      rw [mul_left_comm,ENNReal.mul_inv_cancel hK (ENNReal.natCast_ne_top _),mul_one]
    obtain ⟨C,hC⟩ := hA.indexed_partition hD (Fin (k+1)) (fun _ => b) hB
    refine ⟨k,C,fun i => h (C.cells i) (C.measurable i) ?_⟩
    rw [measureReal_def,hC,show b=π.snd D/(↑(k+1):ℝ≥0∞) from rfl,ENNReal.toReal_div,ENNReal.toReal_natCast]
    have hgt : e⁻¹ < ((k+1:ℕ):ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    have hmul : 1< e*((k+1:ℕ):ℝ) := by rw [← mul_inv_cancel₀ he.ne']; exact mul_lt_mul_of_pos_left hgt he
    exact (div_lt_iff₀ (by positivity)).mpr (measureReal_le_one.trans_lt hmul)
  choose k C hC using hPartition
  let R := fun m x => ∑ i : Fin (k m+1), (stdCondKernel π x ((C m).cells i))^2
  have hm (m : ℕ) : Measurable (R m) :=
    Finset.measurable_sum _ (fun i _ => ((stdCondKernel π).measurable_coe ((C m).measurable i)).pow_const 2)
  have hR (m : ℕ) : (∫⁻ x, R m x ∂π.fst) ≤ (ENNReal.ofReal (1/4 : ℝ))^(m+1) := by
    unfold R
    rw [lintegral_finsetSum _ (fun i _ => ((stdCondKernel π).measurable_coe ((C m).measurable i)).pow_const 2)]
    refine (Finset.sum_le_sum (fun i _ => hC m i)).trans ?_
    have he : (∑ i : Fin (k m+1), π.snd ((C m).cells i))=π.snd D := by
      calc
        _ = ∑' i : Fin (k m+1), π.snd ((C m).cells i) := by simp only [tsum_fintype]
        _ = π.snd (⋃ i, (C m).cells i) := (measure_iUnion (C m).disjoint (C m).measurable).symm
        _ = π.snd D := congrArg π.snd (C m).cover
    rw [← Finset.mul_sum,he]
    have heq : ENNReal.ofReal ((ε m)^2)=(ENNReal.ofReal (1/4 : ℝ))^(m+1) := by
      dsimp [ε]
      rw [pow_right_comm,show (1/2:ℝ)^2=(1/4:ℝ) by norm_num,
        ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/4)]
    rw [heq]
    exact mul_le_of_le_one_right' (by rw [← measure_univ (μ:=π.snd)]; exact measure_mono (subset_univ _))
  have hf : (∫⁻ x, ∑' m, R m x ∂π.fst) ≠ ∞ := by
    rw [lintegral_tsum (fun m => (hm m).aemeasurable)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hR)
    rw [show (∑' m : ℕ,(ENNReal.ofReal (1/4:ℝ))^(m+1)) =
      (∑' m : ℕ,(ENNReal.ofReal (1/4:ℝ))^m) * ENNReal.ofReal (1/4:ℝ) by
        simp_rw [pow_succ,ENNReal.tsum_mul_right],ENNReal.tsum_geometric]
    have hlt : ENNReal.ofReal (1/4:ℝ) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr (by norm_num)
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne') ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hf] with x hx
  intro y hy
  have hle (m : ℕ) : (stdCondKernel π x {y})^2≤R m x := by
    obtain ⟨i,hi⟩ := mem_iUnion.1 ((C m).cover.symm ▸ (show y∈D from hy))
    exact (pow_le_pow_left' (measure_mono (singleton_subset_iff.mpr hi)) 2).trans
      (Finset.single_le_sum (f := fun j : Fin (k m+1) => (stdCondKernel π x ((C m).cells j))^2)
        (fun _ _ => bot_le) (Finset.mem_univ i))
  have hz := ge_of_tendsto (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)
    (Eventually.of_forall hle)
  exact pow_eq_zero_iff (by norm_num : (2:ℕ)≠0) |>.mp (le_bot_iff.mp hz)

#print axioms compact_joining_rows_actual_atoms

end KernelCompact

end
end InvariantsUniversality.Transport.CountBudget
public section
open Set Filter Function MeasureTheory Topology ProbabilityTheory
open scoped ENNReal BigOperators
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.IndependentGraphBudget
namespace InvariantsUniversality.Transport.CountBudget
noncomputable section
set_option linter.unusedSectionVars false

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]
variable (π : Measure (X×Y)) [IsProbabilityMeasure π] [NullSingletonClass π.fst]
variable [Nonempty X] [Nonempty Y]
local instance finalAtomsCountable : Countable (graphMassAtom π.snd) := graphMassAtom_countable π.snd
local instance finalDecEq : DecidableEq (GraphLabels π) := Classical.decEq _

def PrintedCountScore (N : ℕ) (p : CountVector (GraphLabels π) N→X→ℝ≥0∞) : ℝ :=
    ∫ x, ∑' k, (p k x).toReal * (∑' a : graphMassAtom π.snd,
      min ((stdCondKernel π x).real {a.val}) ((k.val (some a):ℝ)/(N:ℝ))) ∂π.fst

theorem printedCountScore_eq (N : ℕ) [NeZero N] (p : CountVector (GraphLabels π) N→X→ℝ≥0∞)
    (hp : CountProb π.fst (graphLabelQuota π) p) :
    ProbScore π.fst (graphCountPayoff π) p=PrintedCountScore π N p := by
  let d := fun x => ∑' k, p k x*graphCountPayoff π k x
  have mD : Measurable d := Measurable.tsum (fun k => (hp.1 k).mul (graphCountPayoff_measurable π k))
  have hD (x : X) : d x≤1 :=
    (ENNReal.tsum_le_tsum (fun k => (mul_le_mul_right (graphCountPayoff_le_one π k x) _).trans_eq
      (mul_one _))).trans_eq (hp.2.1 x)
  change (∫⁻ x, d x ∂π.fst).toReal=PrintedCountScore π N p
  rw [← integral_toReal mD.aemeasurable (ae_of_all _ fun x => (hD x).trans_lt ENNReal.one_lt_top)]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  have hpFin (k : CountVector (GraphLabels π) N) : p k x≠∞ :=
    ENNReal.ne_top_of_tsum_ne_top ((hp.2.1 x).trans_ne ENNReal.one_ne_top) k
  have hwFin (k : CountVector (GraphLabels π) N) : graphCountPayoff π k x≠∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (graphCountPayoff_le_one π k x)
  change (∑' k, p k x * graphCountPayoff π k x).toReal = _
  rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (hpFin k) (hwFin k))]
  apply tsum_congr
  intro k
  rw [ENNReal.toReal_mul]
  congr 1
  unfold graphCountPayoff
  rw [ENNReal.tsum_toReal_eq (fun a => ne_top_of_le_ne_top (measure_ne_top _ _) (min_le_left _ _))]
  apply tsum_congr
  intro a
  have hT : ((k.val (some a):ℝ≥0∞)/(N:ℝ≥0∞))≠∞ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [ENNReal.toReal_min (measure_ne_top _ _) hT,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  rfl

def EveryFiniteGraphBudget : Prop :=
  (∀ N : ℕ, 0<N →
      ∃ T : Fin N→X→Y, (∀ j, MeasurePreserving (T j) π.fst π.snd) ∧
      ∃ p : CountVector (GraphLabels π) N→X→ℝ≥0∞,
      CountProb π.fst (graphLabelQuota π) p ∧
      graphBudgetMinimum π N = graphBudgetTV π (graphBudgetAverage π.fst T) ∧
      graphBudgetMinimum π N = 1-PrintedCountScore π N p ∧
      (∀ p' : CountVector (GraphLabels π) N→X→ℝ≥0∞, CountProb π.fst (graphLabelQuota π) p' →
        PrintedCountScore π N p' ≤ PrintedCountScore π N p) ∧
      graphBudgetMinimum π N ≤ π.snd.real {y | π.snd {y}≠0}ᶜ +
        (1/(N:ℝ)) * (∫ x, ∑' a : graphMassAtom π.snd,
          graphAtomDeficit N ((stdCondKernel π x).real {a.val}) ∂π.fst)) ∧
    Tendsto (graphBudgetMinimum π) atTop (𝓝 (π.snd.real {y | π.snd {y}≠0}ᶜ))

theorem printed_every_finite_budget_nonempty
    (h : (∀ᵐ x ∂π.fst, ∀ y : Y, π.snd {y}=0 → stdCondKernel π x {y}=0) ∨
      ∃ P : Lp ℝ 2 π.snd →L[ℝ] Lp ℝ 2 π.fst, IsCompactOperator P ∧ joiningMarkovRepresents π P) :
    EveryFiniteGraphBudget π := by
  have hRow : ∀ᵐ x ∂π.fst, ∀ y : Y, π.snd {y}=0 → stdCondKernel π x {y}=0 := by
    rcases h with h | ⟨P,hP,hM⟩
    · exact h
    · exact compact_joining_rows_actual_atoms π P hP (joiningMarkovRepresents_indicator π P hM)
  refine ⟨fun N hN => ?_,finite_graph_budget_limit π hRow⟩
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨T,hT,p,hp,hm,hv,hmax,hu⟩ := finite_graph_budget_bound_and_minmax π hRow N
  refine ⟨T,hT,p,hp,hm,?_,?_,hu⟩
  · rw [← printedCountScore_eq π N p hp]
    exact hv
  · intro p' hp'
    rw [← printedCountScore_eq π N p' hp',← printedCountScore_eq π N p hp]
    exact hmax p' hp'

omit [Nonempty X] [Nonempty Y] in
theorem printed_every_finite_budget_10_3_3 :
    let _ : Nonempty X := nonempty_of_isProbabilityMeasure π.fst
    let _ : Nonempty Y := nonempty_of_isProbabilityMeasure π.snd
    ((∀ᵐ x ∂π.fst, ∀ y : Y, π.snd {y}=0 → stdCondKernel π x {y}=0) ∨
      ∃ P : Lp ℝ 2 π.snd →L[ℝ] Lp ℝ 2 π.fst, IsCompactOperator P ∧ joiningMarkovRepresents π P) →
    EveryFiniteGraphBudget π := by
  intro _ _ h
  exact printed_every_finite_budget_nonempty π h

#print axioms printed_every_finite_budget_10_3_3
end
end InvariantsUniversality.Transport.CountBudget
