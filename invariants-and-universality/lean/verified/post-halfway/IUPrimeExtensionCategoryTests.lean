import IUPrimeExtensionResamplingIdeal
import IUBorelCategoryStock

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.PrimeExtension

theorem measurable_baire_continuity {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f : X→Y} (hf : Measurable f) :
    ∃ C : Set X,C∈residual X ∧ ContinuousOn f C := by
  let B := countableBasis Y
  let : Countable B := (countable_countableBasis Y).to_subtype
  have ops (V : B) : ∃ U : Set X,IsOpen U ∧ (f ⁻¹' V.val) =ᵇ U :=
    (hf ((isBasis_countableBasis Y).isOpen V.property).measurableSet).residualEq_isOpen
  choose U ho he using ops
  let C : Set X := {x | ∀ V : B,f x∈V.val ↔ x∈U V}
  have hr : C∈residual X :=
    eventually_countable_forall.2 (fun V => (he V).mem_iff)
  refine ⟨C,hr,(isBasis_countableBasis Y).continuousOn_iff.mpr ?_⟩
  intro V hV
  let v : B := ⟨V,hV⟩
  refine ⟨U v,ho v,?_⟩
  ext x
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨(hc v).mp h,hc⟩
  · rintro ⟨h,hc⟩
    exact ⟨(hc v).mpr h,hc⟩

def categoryFull {Y : Type*} (f : Cantor→Y) (B : Set (Y×Y)) (U : Set CantorPair) : Set Cantor :=
  {a | ∀ᶠ p in residual CantorPair,p∈U → p∈resampleEvent f B a}

def categoryPositive {Y : Type*} (f : Cantor→Y) (B : Set (Y×Y)) (U : Set CantorPair) :
    Set Cantor :=
  {a | ¬IsMeagre (resampleEvent f B a ∩ U)}

theorem categoryFull_eq {Y : Type*} (f : Cantor→Y) (B : Set (Y×Y)) (U : Set CantorPair) :
    categoryFull f B U = (categoryPositive f Bᶜ U)ᶜ := by
  ext a
  change (∀ᶠ p in residual CantorPair,p∈U → p∈resampleEvent f B a) ↔
    ¬¬IsMeagre (resampleEvent f Bᶜ a ∩ U)
  rw [not_not]
  exact Filter.eventually_congr (Eventually.of_forall (fun p => by
    change (p∈U → resampleRead f a p ∈ B) ↔ ¬(resampleRead f a p ∉ B ∧ p∈U)
    tauto))

theorem categoryPositive_eq {Y : Type*} (f : Cantor→Y) (B : Set (Y×Y)) (U : Set CantorPair) :
    categoryPositive f B U = (categoryFull f Bᶜ U)ᶜ := by
  rw [categoryFull_eq,compl_compl,compl_compl]

theorem categoryFull_closed {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : Cantor→Y}
    (hf : Measurable f) {B : Set (Y×Y)} (hB : IsClosed B) (U : Set CantorPair) :
    IsClosed (categoryFull f B U) := by
  obtain ⟨C,hC,hCf⟩ := measurable_baire_continuity hf
  apply IsSeqClosed.isClosed
  intro u a hu hlim
  have res (v : Cantor) : ∀ᶠ p : CantorPair in residual _,shiftResampling v p.1 p.2 ∈ C :=
    (tendsto_residual_of_isOpenMap (continuous_fixed_shiftResampling v)
      ((isOpenMap_snd : IsOpenMap (Prod.snd : CantorPair→Cantor)).comp
        (resampleShear v).isOpenMap)).eventually hC
  have ev (n : ℕ) : ∀ᶠ p : CantorPair in residual _,p∈U → p∈resampleEvent f B (u n) := hu n
  have ev' : ∀ᶠ p : CantorPair in residual _,∀ n,p∈U → p∈resampleEvent f B (u n) :=
    eventually_countable_forall.2 ev
  have res' : ∀ᶠ p : CantorPair in residual _,∀ n,shiftResampling (u n) p.1 p.2 ∈ C :=
    eventually_countable_forall.2 (fun n=>res (u n))
  filter_upwards [res a,ev',res'] with p hCa hep has hp
  have hc : Continuous (fun v=>shiftResampling v p.1 p.2) :=
    continuous_shiftResampling.comp (continuous_id.prodMk continuous_const)
  have hlimC : Tendsto (fun n=>shiftResampling (u n) p.1 p.2) atTop
      (𝓝[C] shiftResampling a p.1 p.2) :=
    tendsto_inf.2 ⟨(hc.tendsto a).comp hlim,tendsto_principal.mpr (Eventually.of_forall has)⟩
  have hlimf := (hCf _ hCa).tendsto.comp hlimC
  change resampleRead f a p ∈ B
  exact hB.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hlimf)
    (Eventually.of_forall (fun n=>hep n hp))

theorem categoryPositive_open {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : Cantor→Y}
    (hf : Measurable f) {B : Set (Y×Y)} (hB : IsOpen B) (U : Set CantorPair) :
    IsOpen (categoryPositive f B U) := by
  rw [categoryPositive_eq]
  exact (categoryFull_closed hf hB.isClosed_compl U).isOpen_compl

theorem categoryPositive_iUnion {Y : Type*} (f : Cantor→Y)
    (T : ℕ→Set (Y×Y)) (U : Set CantorPair) :
    categoryPositive f (⋃ i,T i) U = ⋃ i,categoryPositive f (T i) U := by
  ext a
  change ¬ IsMeagre ((resampleRead f a ⁻¹' (⋃ i,T i)) ∩ U) ↔ _
  rw [preimage_iUnion,iUnion_inter,mem_iUnion]
  constructor
  · intro h
    by_contra! hn
    exact h (isMeagre_iUnion (fun i=>not_not.mp (hn i)))
  · rintro ⟨i,hi⟩ h
    apply hi
    have e : resampleEvent f (T i) a ∩ U = resampleRead f a ⁻¹' T i ∩ U := rfl
    rw [e]
    exact h.mono (subset_iUnion (fun j => resampleRead f a ⁻¹' T j ∩ U) i)

theorem categoryPositive_compl_eq {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : Cantor→Y} (hf : Measurable f)
    {B : Set (Y×Y)} (mB : MeasurableSet B) {U : Set CantorPair} (hU : IsOpen U)
    {P : Set (Set CantorPair)} (hP : IsTopologicalBasis P) (hP0 : ∅∉P) :
    categoryPositive f Bᶜ U =
      ⋃ V : P,if V.val⊆U then (categoryPositive f B V.val)ᶜ else ∅ := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  ext a
  rw [mem_iUnion]
  have h := InvariantsUniversality.BorelCategory.complement_test hP hP0
    (resampleEvent_borel hf mB a).baireMeasurableSet hU
  constructor
  · intro ha
    obtain ⟨v,hv,hb⟩ := h.mp ha
    refine ⟨v,?_⟩
    rw [ite_eq_left hv]
    exact not_not_intro hb
  · rintro ⟨v,hv⟩
    by_cases ha : v.val⊆U
    · have x : a∈(categoryPositive f B v.val)ᶜ := by simpa only [ite_eq_left ha] using hv
      exact h.mpr ⟨v,ha,not_not.mp x⟩
    · simp only [ite_eq_right ha,mem_empty_iff_false] at hv

end InvariantsUniversality.PrimeExtension
