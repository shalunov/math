import IU254TailChart
import IU254ActualShiftTests
import Mathlib.Topology.Baire.LocallyCompactRegular

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

open IdealCategory

theorem rank_card_iff (a : Ordinal.{0}) :
    (Iio a).Countable ↔ a.card ≤ Cardinal.aleph0 := by
  rw [← Set.countable_coe_iff, Ordinal.ToType.mk.toEquiv.countable_iff,
    ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]

/-- Apply the original field test at a varying base to a family of sections
whose full incidence graph is Borel. -/
theorem positive_graph {Z D Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace D] [StandardBorelSpace D] {I : Z → Set (Set Y)}
    (hb : BorelPositivity.{0} I) {x : D → Z} (hx : Measurable x)
    {A : D → Set Y} (hm : MeasurableSet {q : D × Y | q.2 ∈ A q.1}) :
    MeasurableSet {d | A d ∉ I (x d)} :=
  (hb D _ (hm.preimage measurable_snd)).preimage (hx.prodMk measurable_id)

/-- The finite bank uses the very same ranked patches, without imposing
nonemptiness on the index set or on any participating roster. -/
noncomputable def actualBank {J : Set ℕ} (s : SlotIndex J) (hJ : J = {0} ∨ J = univ)
    (A : Set (Reduced s)) (hst : ∀ d ∈ A, ∀ t, tailAction s d t ∈ A)
    {Y ι : Type} [TopologicalSpace Y] {n : ℕ} (I : CellBase J → Set (Set Y))
    (W : Set ((CellBase J × Y) × Witness)) (cols : Reduced s → ι → CellBase J)
    (S : Fin n → Finset ι) (U : Fin n → Set Y) (p : Fin n → ι → Word) :
    Bank (actualStage s hJ A hst) Y n where
  A ξ j d := patch W cols S U p ξ.val j d.val
  I := I

set_option maxHeartbeats 1000000 in
theorem bank_split {J : Set ℕ} (s : SlotIndex J) (hJ : J = {0} ∨ J = univ)
    {Y ι : Type} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {n : ℕ} {I : CellBase J → Set (Set Y)}
    (hi : SigmaIdealField I) (hb : BorelPositivity.{0} I) (hc : ∀ x, BorelCCC I x)
    (hinv : ∀ x y, sameP x y → I x = I y) {W : Set ((CellBase J × Y) × Witness)}
    {cols : Reduced s → ι → CellBase J} (hcols : ∀ i, Continuous (fun d => cols d i))
    {S : Fin n → Finset ι} {U : Fin n → Set Y} (hU : ∀ j, IsOpen (U j))
    {p : Fin n → ι → Word} {A : Set (Reduced s)} (hA : IsClopen A) (hne : A.Nonempty)
    (hst : ∀ d ∈ A, ∀ t, tailAction s d t ∈ A) {a : Ordinal.{0}} (ha : (Iio a).Countable)
    (hgen : ∀ᶠ d in residual (Reduced s), d ∈ A → d ∈ patchTest I Prod.fst W cols S U p a) :
    ¬ IsMeagre (redact s ⁻¹' A ∩ {d | ∀ j, patch W (cols ∘ redact s) S U p a j d ∩
      patch W (cols ∘ redact s) S U p a j (slotTranslate s d) ∉ I d.1}) := by
  let st := actualStage s hJ A hst
  let ξ : Rank := ⟨a,(rank_card_iff a).1 ha⟩
  let B := actualBank s hJ A hst I W cols S U p
  let _ : Nonempty st.D := hne.to_subtype
  let _ : IsCompletelyMetrizableSpace Shift := by
    let _ := PiNat.metricSpace (E := fun _ => Bool)
    let _ := PiNat.completeSpace (E := fun _ => Bool)
    infer_instance
  let _ : PolishSpace st.D := hA.isClosed.polishSpace
  let _ : PolishSpace st.V := st.chart.isClosedEmbedding.polishSpace
  let _ : BorelSpace st.D := inferInstanceAs (BorelSpace A)
  let _ : BorelSpace st.V := inferInstanceAs (BorelSpace (Tail (offsetIndex s)))
  let _ : StandardBorelSpace st.D := standardBorel_of_polish
  let _ : StandardBorelSpace st.V := standardBorel_of_polish
  have hadd : Continuous (fun q : st.D × st.V => q.1 + q.2) :=
    actual_add_continuous s hJ A hst
  let ρ (q : st.D × st.V) : Reduced s × Shift := (q.1.val,st.chart q.2)
  have hρ : Continuous ρ :=
    (continuous_subtype_val.comp continuous_fst).prodMk (st.chart.continuous.comp continuous_snd)
  have hρo : IsOpenMap ρ := hA.isOpen.isOpenMap_subtype_val.prodMap st.chart.isOpenMap
  have mcols := fun i => (hcols i).measurable
  have mU := fun j => (hU j).measurableSet
  have graph (j : Fin n) := measurableSet_patch_graph W S p mcols mU a ha j
  have pull {D : Type} [MeasurableSpace D] (j : Fin n) {f : D → st.D} (hf : Measurable f) :
      MeasurableSet {q : D × Y | q.2 ∈ B.A ξ j (f q.1)} :=
    (graph j).preimage ((measurable_subtype_coe.comp (hf.comp measurable_fst)).prodMk measurable_snd)
  have hgeneric : ∀ᶠ q in residual (st.D × st.V),
      ∀ j, B.A ξ j (q.1 + q.2) ∉ B.I q.1.val.1 := by
    have H := generic_single_shift s hinv hst hgen
    refine ((tendsto_residual_of_isOpenMap hρ hρo).eventually H).mono ?_
    intro q h j
    change patch W cols S U p a j (q.1 + q.2).val ∉ I q.1.val.1
    rw [actual_add]
    exact h q.1.property j
  have inputs : B.Inputs ξ := by
    constructor
    · intro i
      have hx : Measurable (fun q : st.D × st.V => q.1.val.1) :=
        measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)
      have hpos : MeasurableSet {q : st.D × st.V | B.A ξ i (q.1+q.2) ∉ I q.1.val.1} :=
        positive_graph hb hx (A := fun q => B.A ξ i (q.1 + q.2)) (pull i hadd.measurable)
      refine ⟨hpos.baireMeasurableSet,?_⟩
      exact TauCeti.eventually_eventually_left_of_mem_residual
        (s := {q : st.D × st.V | B.A ξ i (q.1+q.2) ∉ I q.1.val.1})
        (hgeneric.mono fun _ h => h i)
    · intro i
      have hx : Measurable (fun q : st.D × st.V × st.V => q.1.val.1) :=
        measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)
      have ml : Measurable (fun q : st.D × st.V × st.V => q.1 + q.2.1) :=
        hadd.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have mr : Measurable (fun q : st.D × st.V × st.V => q.1 + q.2.2) :=
        hadd.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      exact (positive_graph hb hx
        (A := fun q => B.A ξ i (q.1+q.2.1) ∩ B.A ξ i (q.1+q.2.2))
        ((pull i ml).inter (pull i mr))).baireMeasurableSet
    · intro d
      let g (t : Shift) := tailAction s d.val t
      have mg : Measurable g :=
        ((continuous_tailAction s).comp (continuous_const.prodMk continuous_id)).measurable
      have he (t u : st.V) (j : Fin n) :
          B.test ξ d t u j ↔ (st.chart t,st.chart u) ∉ badPair I d.val.1 W cols S U p a g j := by
        change patch W cols S U p a j (d+t).val ∩ patch W cols S U p a j (d+u).val
          ∉ I d.val.1 ↔ _
        rw [actual_add,actual_add]
        rfl
      have ef (j : Fin n) : B.first ξ d j =
          (st.chart.prodCongr st.chart) ⁻¹' firstFailure I d.val.1 W cols S U p a g j := by
        ext q
        simp only [Bank.first,mem_ofPred_eq,mem_preimage,mem_firstFailure,he,not_not]
        rfl
      constructor
      · intro j
        rw [ef]
        exact (measurableSet_firstFailure hb d.val.1 W S p mcols mU a ha mg j).preimage
          (st.chart.prodCongr st.chart).continuous.measurable
      · intro q hq
        have hbad : ∃ j, (st.chart q.1,st.chart q.2) ∈ badPair I d.val.1 W cols S U p a g j := by
          by_contra hn
          exact hq (fun j => (he q.1 q.2 j).2 fun h => hn ⟨j,h⟩)
        obtain ⟨j,hj,_⟩ := exists_firstFailure hbad
        exact ⟨j,by rw [ef]; exact hj⟩
    · intro d i f _ _ hp hfail
      have hm (x : C) : MeasurableSet (B.A ξ i (d+f x)) :=
        (graph i).preimage (measurable_const.prodMk measurable_id)
      obtain ⟨x,y,hne,hgood⟩ := (hc d.val.1).cantor_positive_intersection hi _ hm hp
      exact hfail x y hne hgood
  obtain ⟨change⟩ := actual_change s hJ A hst B ξ hinv
  have hf := (B.fixedRank ξ inputs change).2
  intro hm
  apply hf
  apply (hm.preimage_of_isOpenMap ((pack s).continuous.comp hρ) ((pack s).isOpenMap.comp hρo)).mono
  rintro ⟨d,t⟩ h
  let u := st.chart t
  change redact s (pack s (d.val,u)) ∈ A ∧ _
  refine ⟨by rw [redact_pack]; exact d.property,?_⟩
  intro j
  change patch W cols S U p a j (redact s (pack s (d.val,u))) ∩
    patch W cols S U p a j (redact s (slotTranslate s (pack s (d.val,u)))) ∉ I (pack s (d.val,u)).1
  rw [slotTranslate_pack,redact_pack,redact_pack,pack_base]
  have hj : patch W cols S U p a j d.val ∩ patch W cols S U p a j (d+t).val ∉ I d.val.1 := h j
  rw [actual_add] at hj
  exact hj

#print axioms bank_split

end InvariantsUniversality.LeastSupports.IdealField
