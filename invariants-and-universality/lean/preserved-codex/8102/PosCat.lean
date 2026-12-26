import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Baire.CompleteMetrizable

open Set Filter TopologicalSpace Topology
namespace FD

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The dense open case of Kuratowski–Ulam suffices for arbitrary residual sets. -/
theorem residual_sections [SecondCountableTopology Y] :
    (residual X).curry (residual Y) ≤ residual (X × Y) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro S ⟨ho, hd⟩
  have h : ∀ᶠ x in residual X, ∀ V ∈ countableBasis Y,
      (V ∩ {y | (x,y) ∈ S}).Nonempty := by
    apply (eventually_countable_ball (countable_countableBasis Y)).2
    intro V hv
    have vo := isOpen_of_mem_countableBasis hv
    have vn := nonempty_of_mem_countableBasis hv
    let F := Prod.fst '' (S ∩ Prod.snd ⁻¹' V)
    have hF : IsOpen F := isOpenMap_fst _ (ho.inter (vo.preimage continuous_snd))
    have dF : Dense F := by
      refine dense_iff_inter_open.2 fun U uo un => ?_
      obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, hs⟩ := hd.inter_open_nonempty _ (uo.prod vo) (un.prod vn)
      exact ⟨x, hx, (x,y), ⟨hs,hy⟩, rfl⟩
    apply mem_of_superset (residual_of_dense_open hF dF)
    rintro _ ⟨⟨x,y⟩, ⟨hs,hy⟩, rfl⟩
    exact ⟨y,hy,hs⟩
  apply mem_curry_iff.2
  filter_upwards [h] with x hx
  exact residual_of_dense_open (ho.preimage (Continuous.prodMk_right x))
    ((isBasis_countableBasis Y).dense_iff.2 fun V hv _ => hx V hv)

variable [PolishSpace X] [PolishSpace Y]

theorem cat_approx {S : Set X} (hs : BaireMeasurableSet S) :
    ∃ W : ℕ → Set X, (∀ i, IsGδ (W i) ∧ W i ⊆ S) ∧ IsMeagre (S \ ⋃ i, W i) := by
  obtain ⟨U, ho, he⟩ := hs.residualEq_isOpen
  obtain ⟨D, hg, hd, h⟩ := eventually_residual.mp (eventuallyEqSet_iff.mp he)
  refine ⟨fun _ => U ∩ D, fun _ => ⟨ho.isGδ.inter hg, fun x hx =>
    (h x hx.2).mpr hx.1⟩, ?_⟩
  apply mem_of_superset (residual_of_dense_Gδ hg hd)
  exact fun x hx hx' => hx'.2 (mem_iUnion.mpr ⟨0, (h x hx).mp hx'.1, hx⟩)

/-- The Baire property converts nonmeagreness of a complement locally into
meagreness on some smaller basis open. -/
private theorem cat_dual {A V : Set Y} (ha : BaireMeasurableSet A) (hv : IsOpen V) :
    ¬ IsMeagre (Aᶜ ∩ V) ↔ ∃ U ∈ countableBasis Y, U ⊆ V ∧ IsMeagre (A ∩ U) := by
  constructor
  · intro h
    obtain ⟨O, ho, e⟩ := ha.compl.residualEq_isOpen
    have he := eventuallyEqSet_iff.mp e
    have hn : (O ∩ V).Nonempty := by
      by_contra hn
      apply h
      filter_upwards [he] with y hy
      exact fun hm => hn ⟨y, hy.mp hm.1, hm.2⟩
    obtain ⟨y, hy⟩ := hn
    obtain ⟨U, hu, _, hu'⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy (ho.inter hv)
    refine ⟨U, hu, hu'.trans inter_subset_right, ?_⟩
    filter_upwards [he] with z hz
    exact fun hm => (hz.mpr (hu' hm.2).1) hm.1
  · rintro ⟨U, hu, huv, hm⟩ hn
    apply not_isMeagre_of_isOpen (isOpen_of_mem_countableBasis hu)
      (nonempty_of_mem_countableBasis hu)
    apply (hm.union hn).mono
    intro y hy
    by_cases h : y ∈ A
    · exact Or.inl ⟨h, hy⟩
    · exact Or.inr ⟨h, huv hy⟩

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

omit [PolishSpace X] in
/-- Borel section tests localized to every open set, so that the complement
step can be performed using a countable basis. -/
theorem cat_section_open {S : Set (X × Y)} (hs : MeasurableSet S) :
    ∀ V : Set Y, IsOpen V → MeasurableSet {x | ¬ IsMeagre ((Prod.mk x ⁻¹' S) ∩ V)} := by
  induction S, hs using MeasurableSet.induction_on_open with
  | isOpen S ho =>
    intro V hv
    convert (isOpenMap_fst _ (ho.inter (hv.preimage continuous_snd))).measurableSet using 1
    ext x
    constructor
    · intro h
      obtain ⟨y, hy, hy'⟩ := nonempty_of_not_isMeagre h
      exact ⟨(x,y), ⟨hy,hy'⟩,rfl⟩
    · rintro ⟨⟨x,y⟩, ⟨hy,hy'⟩,rfl⟩
      exact not_isMeagre_of_isOpen ((ho.preimage (Continuous.prodMk_right x)).inter hv)
        ⟨y, hy, hy'⟩
  | compl S hs ih =>
    intro V hv
    let B := {U ∈ countableBasis Y | U ⊆ V}
    have hc : B.Countable := (countable_countableBasis Y).mono (sep_subset _ _)
    have hm : MeasurableSet (⋃ U ∈ B, {x | ¬ IsMeagre ((Prod.mk x ⁻¹' S) ∩ U)}ᶜ) :=
      MeasurableSet.biUnion hc fun U hu => (ih U (isOpen_of_mem_countableBasis hu.1)).compl
    convert hm using 1
    ext x
    rw [mem_ofPred_eq, preimage_compl,
      cat_dual (measurable_prodMk_left hs).baireMeasurableSet hv]
    simp only [B, mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_not, exists_prop, and_assoc]
  | iUnion f _ _ ih =>
    intro V hv
    convert MeasurableSet.iUnion (fun i => ih i V hv) using 1
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, preimage_iUnion, iUnion_inter]
    exact not_iff_not.mpr ⟨fun h i => h.mono (subset_iUnion _ i), isMeagre_iUnion⟩ |>.trans
      not_forall

omit [PolishSpace X] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] in
/-- Kuratowski–Ulam for sets with the Baire property. -/
theorem cat_KU {S : Set (X × Y)} (hs : BaireMeasurableSet S) :
    IsMeagre S ↔ IsMeagre {x | ¬ IsMeagre {y | (x,y) ∈ S}} := by
  have e : IsMeagre {x | ¬ IsMeagre {y | (x,y) ∈ S}} ↔
      Sᶜ ∈ (residual X).curry (residual Y) := by
    simp only [IsMeagre, compl_ofPred, not_not]
    rfl
  rw [e]
  refine ⟨fun h => residual_sections h, fun h => ?_⟩
  obtain ⟨U, ho, he⟩ := hs.residualEq_isOpen
  have ht : Uᶜ ∈ (residual X).curry (residual Y) := by
    filter_upwards [h, (eventuallyEqSet_iff.mp he).filter_mono residual_sections] with p hp he'
    exact fun hu => hp (he'.mpr hu)
  have hU : IsMeagre (Prod.fst '' U) := by
    filter_upwards [mem_curry_iff.mp ht] with x hx
    rintro ⟨⟨x,y⟩, hu, rfl⟩
    exact not_isMeagre_of_isOpen (ho.preimage (Continuous.prodMk_right x)) ⟨y, hu⟩ hx
  filter_upwards [eventuallyEqSet_iff.mp he,
    IsMeagre.preimage_of_isOpenMap continuous_fst isOpenMap_fst hU] with p hp hp'
  exact fun hps => hp' ⟨p, hp.mp hps, rfl⟩

omit [PolishSpace X] in
theorem cat_section {S : Set (X × Y)} (hs : MeasurableSet S) :
    MeasurableSet {x | ¬ IsMeagre {y | (x,y) ∈ S}} ∧
      (IsMeagre S ↔ IsMeagre {x | ¬ IsMeagre {y | (x,y) ∈ S}}) := by
  refine ⟨?_, cat_KU hs.baireMeasurableSet⟩
  simpa only [inter_univ, Set.preimage] using cat_section_open hs univ isOpen_univ

#print axioms residual_sections
#print axioms cat_dual
#print axioms cat_section_open
#print axioms cat_KU
#print axioms cat_section
#print axioms cat_approx
end FD
