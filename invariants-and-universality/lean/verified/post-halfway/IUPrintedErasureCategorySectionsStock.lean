import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Filter Topology TopologicalSpace Function MeasureTheory
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def nonmeagreSection (A : Set (X×Y)) (U : Set Y) : Set X :=
  {x | ¬IsMeagre (((fun y : Y=>(x,y)) ⁻¹' A)∩U)}

/-- Localization of a Baire-property test to a genuine nonempty
neighborhood with a meagre complement there. -/
theorem localize_meagre_complement [BaireSpace Y] {A U : Set Y} (hA : BaireMeasurableSet A)
    (hU : IsOpen U) (h : ¬IsMeagre (A∩U)) :
    ∃ V : Set Y,IsOpen V ∧ V.Nonempty ∧ V⊆U ∧ IsMeagre (Aᶜ∩V) := by
  obtain ⟨O,hO,he⟩ := hA.residualEq_isOpen
  have hne : (O∩U).Nonempty := by
    by_contra hn
    apply h
    change ∀ᶠ y in residual Y,y∈(A∩U)ᶜ
    filter_upwards [Filter.eventuallyEqSet_iff.mp he] with y hy
    exact fun hy'=>hn ⟨y,hy.mp hy'.1,hy'.2⟩
  refine ⟨O∩U,hO.inter hU,hne,inter_subset_right,?_⟩
  change ∀ᶠ y in residual Y,y∈(Aᶜ∩(O∩U))ᶜ
  filter_upwards [Filter.eventuallyEqSet_iff.mp he] with y hy
  exact fun hy'=>hy'.1 (hy.mpr hy'.2.1)

theorem section_compl_iff [BaireSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {A : Set (X×Y)} (hA : MeasurableSet A)
    {basis : Set (Set Y)} (hB : IsTopologicalBasis basis) {U : Set Y} (hU : IsOpen U) (x : X) :
    x∈nonmeagreSection Aᶜ U ↔
      ∃ V∈basis, V.Nonempty ∧ V⊆U ∧ x∉nonmeagreSection A V := by
  let S : Set Y := (fun y : Y=>(x,y)) ⁻¹' A
  have hS : MeasurableSet S := hA.preimage (measurable_const.prodMk measurable_id)
  change ¬IsMeagre (Sᶜ∩U) ↔ ∃ V∈basis,V.Nonempty ∧ V⊆U ∧ ¬¬IsMeagre (S∩V)
  constructor
  · intro h
    obtain ⟨O,oO,⟨y,hy⟩,hOU,hsmall⟩ := localize_meagre_complement hS.compl.baireMeasurableSet hU h
    obtain ⟨V,hV,hVy,hVO⟩ := hB.exists_subset_of_mem_open hy oO
    exact ⟨V,hV,⟨y,hVy⟩,hVO.trans hOU,not_not.mpr
      (by simpa only [compl_compl] using hsmall.mono (inter_subset_inter subset_rfl hVO))⟩
  · rintro ⟨V,hV,hn,hvu,hh⟩ hh'
    apply not_isMeagre_of_isOpen (hB.isOpen hV) hn
    apply ((not_not.mp hh).union hh').mono
    intro y hy
    by_cases hyS : y∈S
    · exact Or.inl ⟨hyS,hy⟩
    · exact Or.inr ⟨hyS,hvu hy⟩

theorem nonmeagreSection_measurable [BaireSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {basis : Set (Set Y)} (hB : IsTopologicalBasis basis) (hBc : basis.Countable)
    {A : Set (X×Y)} (hA : MeasurableSet A) {U : Set Y} (hU : IsOpen U) :
    MeasurableSet (nonmeagreSection A U) := by
  revert U
  apply MeasurableSet.induction_on_open (C:=fun t _=>∀ U,IsOpen U→MeasurableSet (nonmeagreSection t U))
  · intro A hA U hU
    have eq : nonmeagreSection A U=Prod.fst '' (A∩Prod.snd ⁻¹' U) := by
      ext x
      constructor
      · intro h
        obtain ⟨y,ha,hu⟩ := nonempty_of_not_isMeagre h
        exact ⟨(x,y),⟨ha,hu⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨ha,hu⟩,rfl⟩
        exact not_isMeagre_of_isOpen ((hA.preimage (continuous_const.prodMk continuous_id)).inter hU)
          ⟨y,ha,hu⟩
    rw [eq]
    exact (isOpenMap_fst _ (hA.inter (hU.preimage continuous_snd))).measurableSet
  · intro A hA ih U hU
    let J := {V : basis // V.1.Nonempty ∧ V.1⊆U}
    let _ : Countable basis := hBc.to_subtype
    have eq : nonmeagreSection Aᶜ U=⋃ V : J,(nonmeagreSection A V.1.1)ᶜ := by
      ext x
      rw [section_compl_iff hA hB hU]
      exact ⟨fun ⟨V,hV,hn,hs,hm⟩=>mem_iUnion.mpr ⟨⟨⟨V,hV⟩,hn,hs⟩,hm⟩,
        fun hx=>by
          obtain ⟨⟨⟨V,hV⟩,hn,hs⟩,hm⟩ := mem_iUnion.mp hx
          exact ⟨V,hV,hn,hs,hm⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun V=>(ih _ (hB.isOpen V.1.2)).compl
  · intro A _ _ ih U hU
    have eq : nonmeagreSection (⋃ n,A n) U=⋃ n,nonmeagreSection (A n) U := by
      ext x
      change ¬IsMeagre (((fun y : Y=>(x,y)) ⁻¹' ⋃ n,A n)∩U) ↔ _
      rw [preimage_iUnion,iUnion_inter]
      constructor
      · intro hn
        by_contra h
        exact hn (isMeagre_iUnion fun n=>not_not.mp (fun e=>h (mem_iUnion.mpr ⟨n,e⟩)))
      · intro h hn
        obtain ⟨n,hn'⟩ := mem_iUnion.mp h
        exact hn' (hn.mono (subset_iUnion (fun j=>((fun y : Y=>(x,y)) ⁻¹' A j)∩U) n))
    rw [eq]
    exact MeasurableSet.iUnion fun n=>ih n U hU
  exact hA

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.nonmeagreSection_measurable
