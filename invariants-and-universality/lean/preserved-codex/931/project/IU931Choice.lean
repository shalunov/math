import IU931Infinite
import IUPrintedIdealChoice9101

/-! Discharge the two ordinary selectors. Use the obstruction fields on
the actual row relation, transporting the output to any requested universe. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Filter MeasureTheory MeasureCategory BorelCategory
open MarkedFreeze.CanonicalCompactRead (exists_borel_selection_of_positive_sections)
open MarkedFreeze.CategoryFieldRead (exists_borel_selection_of_nonmeager_sections)
open MarkedFreeze.RowFiniteChoice
open JPCube (Cantor fairHaar)

universe u v w

theorem ordinary_m (Z : Type u) [MeasurableSpace Z] [StandardBorelSpace Z] :
    OrdinaryM.{u,v} Z := by
  intro Y mY sY μ pμ Q mq hq
  exact exists_borel_selection_of_positive_sections μ mq hq

theorem ordinary_c (Z : Type u) [MeasurableSpace Z] [StandardBorelSpace Z] :
    OrdinaryC.{u,v} Z := by
  intro Y tY pY mY bY Q mq hq
  rcases isEmpty_or_nonempty Z with hz | hz
  · exact ⟨isEmptyElim, measurable_of_empty _, fun z => isEmptyElim z⟩
  obtain ⟨z⟩ := hz
  let : Nonempty Y := ⟨(nonempty_of_not_isMeagre (hq z)).choose⟩
  let := upgradeStandardBorel Z
  exact exists_borel_selection_of_nonmeager_sections mq hq

variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

theorem ec_measure (h : EC.{u,w} E) : ChoiceM.{u,v} E := by
  obtain ⟨Z,mZ,sZ,R,f,d,hc⟩ := h
  exact EC_M d hc (ordinary_m Z)

theorem ec_category (h : EC.{u,w} E) : ChoiceC.{u,v} E := by
  obtain ⟨Z,mZ,sZ,R,f,d,hc⟩ := h
  exact EC_C d hc (ordinary_c Z)

private theorem decode_choice {Y : Type v} [MeasurableSpace Y] {g : Y → Cantor}
    (mg : Measurable g) {P : Set (Rows × Cantor)}
    (h : CountableChoice eThree ((fun p : Rows × Y => (p.1,g p.2)) ⁻¹' P)) :
    CountableChoice eThree P := by
  obtain ⟨s,ms,sel,inv⟩ := h
  refine ⟨fun x => g ∘ s x, measurable_pi_iff.mpr (fun i =>
    mg.comp ((measurable_pi_apply i).comp ms)), sel, ?_⟩
  intro x y he
  rw [range_comp, range_comp, inv x y he]

private theorem coded_field {Y : Type v} [MeasurableSpace Y] {g : Y → Cantor}
    (mg : Measurable g) {P : Set (Rows × Cantor)}
    (mp : MeasurableSet P) (ip : Invariant eThree P) :
    MeasurableSet ((fun p : Rows × Y => (p.1,g p.2)) ⁻¹' P) ∧
      Invariant eThree ((fun p : Rows × Y => (p.1,g p.2)) ⁻¹' P) :=
  ⟨mp.preimage (measurable_fst.prodMk (mg.comp measurable_snd)),
    fun x y h => congrArg (Set.preimage g) (ip x y h)⟩

theorem eThree_not_measure : ¬ ChoiceM.{0,v} eThree := by
  intro h
  obtain ⟨P,mp,ip,full,_,bad⟩ := printed_row_conull_no_invariant_countable_choice
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Function.Injective Bool.toNat by decide)).polishSpace
  let Y := ULift.{v} Cantor
  let e : Y ≃ₜ Cantor := Homeomorph.ulift
  let : PolishSpace Y := e.isClosedEmbedding.polishSpace
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let μ := fairHaar.map e.symm
  have : IsProbabilityMeasure μ :=
    ⟨by rw [show μ = fairHaar.map e.symm from rfl, Measure.map_apply e.symm.measurable
      MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨mq,iq⟩ := coded_field e.measurable mp ip
  apply bad
  apply decode_choice e.measurable
  apply h Y μ _ mq iq
  intro x
  change 0 < fairHaar.map e.symm (e ⁻¹' Section P x)
  rw [Measure.map_apply e.symm.measurable (show MeasurableSet (e ⁻¹' Section P x) from
    mq.preimage measurable_prodMk_left)]
  have he : e.symm ⁻¹' (e ⁻¹' Section P x) = Section P x := by ext; simp
  rw [he, measure_congr (show Section P x =ᵐ[fairHaar] univ from
    ae_eq_univ.mpr (ae_iff.mp (full x))), measure_univ]
  exact zero_lt_one

theorem eThree_not_category : ¬ ChoiceC.{0,v} eThree := by
  intro h
  obtain ⟨_,Q,_,mq,_,iq,_,full,_,bad⟩ := printed_row_two_field_obstruction_2_1_2
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Function.Injective Bool.toNat by decide)).polishSpace
  let Y := ULift.{v} Cantor
  let e : Y ≃ₜ Cantor := Homeomorph.ulift
  let : PolishSpace Y := e.isClosedEmbedding.polishSpace
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨mb,ib⟩ := coded_field e.measurable mq iq
  apply bad
  apply decode_choice e.measurable
  apply h Y _ mb ib
  intro x hm
  have small : IsMeagre (e ⁻¹' Section Q x) := hm
  have back := small.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap
  obtain ⟨y,hy,hn⟩ := (dense_of_mem_residual (inter_mem
    (show Section Q x ∈ residual Cantor from full x) back)).nonempty
  exact hn (by simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hy)

theorem measure_no_eThree (h : ChoiceM.{u,v} E) : ¬ ∃ f, Reduction eThree E f := by
  rintro ⟨f,d⟩
  exact eThree_not_measure (M_down d h)

theorem category_no_eThree (h : ChoiceC.{u,v} E) : ¬ ∃ f, Reduction eThree E f := by
  rintro ⟨f,d⟩
  exact eThree_not_category (C_down d h)

end InvariantsUniversality.ProductsAndOrbit931
