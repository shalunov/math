import IU231Masks
import IUPrimeExtensionCategoryRank

/-! Least-Supports.tex, §2.3.1, lines 585–594. The local nonmeagreness
and fullness arguments in IUPrimeExtensionCategoryTests and
IUPrimeExtensionCategoryRank are applied here to arbitrary dependent
Polish factors, with the literal replacement operation on these inputs.
The countable basis and relative continuity lemmas are used directly. -/

open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.PrimeExtension

namespace InvariantsUniversality.Resampling

variable {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)]

private abbrev InputPair (X : ℕ → Type*) := (∀ i, X i) × (∀ i, X i)

private def catEvent {Y : Type*} (f : (∀ i, X i) → Y) (B : Set (Y × Y)) (a : Cantor) :
    Set (InputPair X) := readPair f a ⁻¹' B

private def catFull {Y : Type*} (f : (∀ i, X i) → Y) (B : Set (Y×Y)) (U : Set (InputPair X)) : Set Cantor :=
  {a | ∀ᶠ p in residual (InputPair X),p∈U → p∈catEvent f B a}

private def catPos {Y : Type*} (f : (∀ i, X i) → Y) (B : Set (Y×Y)) (U : Set (InputPair X)) :
    Set Cantor :=
  {a | ¬IsMeagre (catEvent f B a ∩ U)}

private theorem catFull_eq {Y : Type*} (f : (∀ i, X i) → Y) (B : Set (Y×Y)) (U : Set (InputPair X)) :
    catFull f B U = (catPos f Bᶜ U)ᶜ := by
  ext a
  change (∀ᶠ p in residual (InputPair X),p∈U → p∈catEvent f B a) ↔
    ¬¬IsMeagre (catEvent f Bᶜ a ∩ U)
  rw [not_not]
  exact Filter.eventually_congr (Eventually.of_forall (fun p => by
    change (p∈U → readPair f a p ∈ B) ↔ ¬(readPair f a p ∉ B ∧ p∈U)
    tauto))

private theorem catPos_eq {Y : Type*} (f : (∀ i, X i) → Y) (B : Set (Y×Y)) (U : Set (InputPair X)) :
    catPos f B U = (catFull f Bᶜ U)ᶜ := by
  rw [catFull_eq,compl_compl,compl_compl]

variable [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

private theorem catFull_closed {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : (∀ i, X i) → Y}
    (hf : Measurable f) {B : Set (Y×Y)} (hB : IsClosed B) (U : Set (InputPair X)) :
    IsClosed (catFull f B U) := by
  obtain ⟨C,hC,hCf⟩ := measurable_baire_continuity hf
  apply IsSeqClosed.isClosed
  intro u a hu hlim
  have res (v : Cantor) : ∀ᶠ p : (InputPair X) in residual _,splice (bitsSupport v) p.1 p.2 ∈ C :=
    (tendsto_residual_of_isOpenMap (continuous_splice (bitsSupport v))
      (isOpenMap_splice (bitsSupport v))).eventually hC
  have ev (n : ℕ) : ∀ᶠ p : (InputPair X) in residual _,p∈U → p∈catEvent f B (u n) := hu n
  have ev' : ∀ᶠ p : (InputPair X) in residual _,∀ n,p∈U → p∈catEvent f B (u n) :=
    eventually_countable_forall.2 ev
  have res' : ∀ᶠ p : (InputPair X) in residual _,∀ n,splice (bitsSupport (u n)) p.1 p.2 ∈ C :=
    eventually_countable_forall.2 (fun n=>res (u n))
  filter_upwards [res a,ev',res'] with p hCa hep has hp
  have hc : Continuous (fun v=>splice (bitsSupport v) p.1 p.2) :=
    continuous_splice_code p.1 p.2
  have hlimC : Tendsto (fun n=>splice (bitsSupport (u n)) p.1 p.2) atTop
      (𝓝[C] splice (bitsSupport a) p.1 p.2) :=
    tendsto_inf.2 ⟨(hc.tendsto a).comp hlim,tendsto_principal.mpr (Eventually.of_forall has)⟩
  have hlimf := (hCf _ hCa).tendsto.comp hlimC
  change readPair f a p ∈ B
  exact hB.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hlimf)
    (Eventually.of_forall (fun n=>hep n hp))

private theorem catPos_open {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : (∀ i, X i) → Y}
    (hf : Measurable f) {B : Set (Y×Y)} (hB : IsOpen B) (U : Set (InputPair X)) :
    IsOpen (catPos f B U) := by
  rw [catPos_eq]
  exact (catFull_closed hf hB.isClosed_compl U).isOpen_compl

omit [∀ i, PolishSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] in
private theorem catPos_iUnion {Y : Type*} (f : (∀ i, X i) → Y)
    (T : ℕ→Set (Y×Y)) (U : Set (InputPair X)) :
    catPos f (⋃ i,T i) U = ⋃ i,catPos f (T i) U := by
  ext a
  change ¬ IsMeagre ((readPair f a ⁻¹' (⋃ i,T i)) ∩ U) ↔ _
  rw [preimage_iUnion,iUnion_inter,mem_iUnion]
  constructor
  · intro h
    by_contra! hn
    exact h (isMeagre_iUnion (fun i=>not_not.mp (hn i)))
  · rintro ⟨i,hi⟩ h
    apply hi
    have e : catEvent f (T i) a ∩ U = readPair f a ⁻¹' T i ∩ U := rfl
    rw [e]
    exact h.mono (subset_iUnion (fun j => readPair f a ⁻¹' T j ∩ U) i)

private theorem catEvent_borel {Y : Type*} [MeasurableSpace Y]
    {f : (∀ i, X i) → Y} (hf : Measurable f) {B : Set (Y×Y)}
    (mB : MeasurableSet B) (a : Cantor) : MeasurableSet (catEvent f B a) :=
  mB.preimage ((hf.comp measurable_fst).prodMk
    (hf.comp (continuous_splice (bitsSupport a)).measurable))

private theorem catPos_compl_eq {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : (∀ i, X i) → Y} (hf : Measurable f)
    {B : Set (Y×Y)} (mB : MeasurableSet B) {U : Set (InputPair X)} (hU : IsOpen U)
    {P : Set (Set (InputPair X))} (hP : IsTopologicalBasis P) (hP0 : ∅∉P) :
    catPos f Bᶜ U =
      ⋃ V : P,if V.val⊆U then (catPos f B V.val)ᶜ else ∅ := by
  ext a
  rw [mem_iUnion]
  have h := InvariantsUniversality.BorelCategory.complement_test hP hP0
    (catEvent_borel hf mB a).baireMeasurableSet hU
  constructor
  · intro ha
    obtain ⟨v,hv,hb⟩ := h.mp ha
    refine ⟨v,?_⟩
    rw [ite_eq_left hv]
    exact not_not_intro hb
  · rintro ⟨v,hv⟩
    by_cases ha : v.val⊆U
    · have x : a∈(catPos f B v.val)ᶜ := by simpa only [ite_eq_left ha] using hv
      exact h.mpr ⟨v,ha,not_not.mp x⟩
    · simp only [ite_eq_right ha,mem_empty_iff_false] at hv

variable [∀ i, Nonempty (X i)]

private theorem catPos_preserves_rank {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : (∀ i, X i) → Y} (hf : Measurable f)
    {a : Ordinal.{0}} {B : Set (Y×Y)} (hB : PrimeSigma a B)
    {U : Set (InputPair X)} (hU : IsOpen U) :
    PrimeSigma a (catPos f B U) := by
  obtain ⟨P,hPcnt,hP0,hP⟩ := exists_countable_basis (InputPair X)
  let : Countable P := hPcnt.to_subtype
  let p0 : InputPair X := Classical.choice (inferInstance : Nonempty (InputPair X))
  obtain ⟨V,hV,_,_⟩ := hP.exists_subset_of_mem_open (Set.mem_univ p0) isOpen_univ
  let : Nonempty P := ⟨⟨V,hV⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ×P)
  revert U
  induction hB with
  | openSet a B hb =>
    intro U hU
    exact PrimeSigma.openSet a _ (catPos_open hf hb U)
  | countableUnion a b T hb hlt hT ih =>
    intro U hU
    rw [catPos_iUnion]
    let piece (v : ℕ×P) : Set Cantor :=
      if v.2.val⊆U then catPos f (T v.1) v.2.val else univ
    have cp (v : ℕ×P) : PrimeSigma (b v.1) (piece v) := by
      by_cases h : v.2.val⊆U
      · simpa only [piece,ite_eq_left h] using ih v.1 (hP.isOpen v.2.property)
      · simpa only [piece,ite_eq_right h] using
          (PrimeSigma.openSet (b v.1) (Set.univ : Set Cantor) isOpen_univ)
    have eq : (⋃ i,catPos f (T i)ᶜ U) = ⋃ n,(piece (e n))ᶜ := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        rw [catPos_compl_eq hf (hT i).measurableSet hU hP hP0] at hi
        obtain ⟨V,hv⟩ := mem_iUnion.mp hi
        obtain ⟨n,hn⟩ := he (i,V)
        refine ⟨n,?_⟩
        rw [hn]
        by_cases h : V.val⊆U
        · simpa only [piece,ite_eq_left h] using hv
        · simp only [ite_eq_right h,mem_empty_iff_false] at hv
      · rintro ⟨n,hn⟩
        refine ⟨(e n).1,?_⟩
        rw [catPos_compl_eq hf (hT (e n).1).measurableSet hU hP hP0]
        apply mem_iUnion.mpr
        refine ⟨(e n).2,?_⟩
        by_cases h : (e n).2.val ⊆ U
        · simpa only [piece,ite_eq_left h] using hn
        · exact False.elim (hn (by simp [piece,h]))
    rw [eq]
    exact PrimeSigma.countableUnion a (fun n=>b (e n).1) (fun n=>piece (e n))
      (fun n=>hb _) (fun n=>hlt _) (fun n=>cp _)

private theorem catFull_preserves_rank {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : (∀ i, X i) → Y} (hf : Measurable f)
    {a : Ordinal.{0}} {B : Set (Y×Y)} (hB : PrimePi a B)
    {U : Set (InputPair X)} (hU : IsOpen U) : PrimePi a (catFull f B U) := by
  rw [catFull_eq,PrimePi,compl_compl]
  exact catPos_preserves_rank hf hB hU


variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : (∀ i, X i) → Y}

/-- The nonmeagre-section quantifier keeps the original additive rank. -/
theorem category_rank_sigma (hf : Measurable f) {α : Ordinal.{0}} (B : Set (Y × Y))
    (hB : PrimeSigma α B) :
    PrimeSigma α {a : Cantor | ∃ᶠ p in residual ((∀ i, X i) × (∀ i, X i)), readPair f a p ∈ B} := by
  have h := catPos_preserves_rank hf hB (U := univ) isOpen_univ
  simp only [catPos,inter_univ] at h
  exact h

/-- The comeagre-section quantifier keeps the original multiplicative rank. -/
theorem category_rank_pi (hf : Measurable f) {α : Ordinal.{0}} (B : Set (Y × Y))
    (hB : PrimePi α B) :
    PrimePi α {a : Cantor | ∀ᶠ p in residual ((∀ i, X i) × (∀ i, X i)), readPair f a p ∈ B} := by
  have h := catFull_preserves_rank hf hB (U := univ) isOpen_univ
  simp only [catFull,mem_univ,true_implies] at h
  exact h

#print axioms catFull_closed
#print axioms catPos_open
#print axioms catPos_preserves_rank
#print axioms catFull_preserves_rank
#print axioms category_rank_sigma
#print axioms category_rank_pi

end InvariantsUniversality.Resampling
