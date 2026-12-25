-- §2.4.1 private build. Only the import header was narrowed, with the public proof unchanged.
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable

namespace InvariantsUniversality.BorelCategory
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

universe u v
variable {P : Type u} {Y : Type v}
  [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [BaireSpace Y]

def Section (A : Set (P×Y)) (x : P) : Set Y := (fun y=>(x,y)) ⁻¹' A

def largeParameters (A : Set (P×Y)) (U : Set Y) : Set P :=
  {x | ¬IsMeagre (Section A x∩U)}

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem complement_test {B : Set (Set Y)} (hB : IsTopologicalBasis B)
    (hB0 : ∅∉B) {Q U : Set Y} (hQ : BaireMeasurableSet Q) (hU : IsOpen U) :
    ¬IsMeagre (Qᶜ∩U) ↔ ∃ V : B,V.val⊆U ∧ IsMeagre (Q∩V.val) := by
  constructor
  · intro hn
    obtain ⟨O,hO,hEq⟩ := (hQ.compl.inter hU.baireMeasurableSet).residualEq_isOpen
    have hne : ((Qᶜ∩U)∩O).Nonempty := by
      by_contra he
      apply hn
      dsimp [IsMeagre]
      filter_upwards [eventuallyEqSet_iff.mp hEq] with y hy
      exact fun hd=>he ⟨y,hd,hy.mp hd⟩
    obtain ⟨x,hx⟩ := hne
    obtain ⟨V,hV,_hxV,hVU⟩ := hB.exists_subset_of_mem_open (show x∈O∩U from ⟨hx.2,hx.1.2⟩) (hO.inter hU)
    refine ⟨⟨V,hV⟩,hVU.trans inter_subset_right,?_⟩
    dsimp [IsMeagre]
    filter_upwards [eventuallyEqSet_iff.mp hEq] with y hy
    exact fun hd=>(hy.mpr (hVU hd.2).1).1 hd.1
  · rintro ⟨V,hVU,hV⟩ hm
    have hn : V.val.Nonempty := nonempty_iff_ne_empty.mpr fun h=>hB0 (h ▸ V.property)
    apply not_isMeagre_of_isOpen (hB.isOpen V.property) hn
    apply (hV.union hm).mono
    intro y hy
    by_cases h : y∈Q
    · exact Or.inl ⟨h,hy⟩
    · exact Or.inr ⟨h,hVU hy⟩

theorem measurableSet_largeParameters [BorelSpace (P×Y)] [SecondCountableTopology Y]
    {A : Set (P×Y)} (hA : MeasurableSet A) {U : Set Y} (hU : IsOpen U) :
    MeasurableSet (largeParameters A U) := by
  obtain ⟨B,cB,nB,hB⟩ := exists_countable_basis Y
  let : Countable B := cB.to_subtype
  revert U
  induction A,hA using MeasurableSet.induction_on_open with
  | isOpen H hH =>
    intro U hU
    have hh : largeParameters H U = Prod.fst '' (H∩(univ×ˢU)) := by
      ext x
      constructor
      · intro h
        obtain ⟨y,hy⟩ := nonempty_of_not_isMeagre h
        exact ⟨(x,y),⟨hy.1,mem_univ _,hy.2⟩,rfl⟩
      · rintro ⟨⟨x',y⟩,hy,rfl⟩
        exact not_isMeagre_of_isOpen
          ((hH.preimage (continuous_const.prodMk continuous_id)).inter hU) ⟨y,hy.1,hy.2.2⟩
    rw [hh]
    exact (isOpenMap_fst _ (hH.inter (isOpen_univ.prod hU))).measurableSet
  | compl H mH ih =>
    intro U hU
    let S (V : B) : Set P := if V.val⊆U then (largeParameters H V.val)ᶜ else ∅
    have he : largeParameters Hᶜ U = ⋃ V,S V := by
      ext x
      have hm : MeasurableSet (Section H x) := mH.preimage measurable_prodMk_left
      change ¬IsMeagre ((Section H x)ᶜ∩U) ↔ x∈⋃ V,S V
      rw [complement_test hB nB hm.baireMeasurableSet hU]
      constructor
      · rintro ⟨V,hV,hm⟩
        exact mem_iUnion.mpr ⟨V,by simpa [S,hV,largeParameters] using hm⟩
      · intro hx
        obtain ⟨V,hV⟩ := mem_iUnion.mp hx
        by_cases hVU : V.val⊆U
        · exact ⟨V,hVU,by simpa [S,hVU,largeParameters] using hV⟩
        · simp [S,hVU] at hV
    rw [he]
    apply MeasurableSet.iUnion
    intro V
    dsimp [S]
    split_ifs
    · exact (ih (hB.isOpen V.property)).compl
    · exact MeasurableSet.empty
  | iUnion H _mH _ ih =>
    intro U hU
    have he : largeParameters (⋃ n,H n) U = ⋃ n,largeParameters (H n) U := by
      ext x
      have hZ : Section (⋃ n,H n) x∩U = ⋃ n,Section (H n) x∩U := by
        simp only [Section,preimage_iUnion,iUnion_inter]
      change ¬IsMeagre (Section (⋃ n,H n) x∩U) ↔ x∈⋃ n,largeParameters (H n) U
      rw [hZ]
      constructor
      · intro h
        by_contra! hn
        exact h (isMeagre_iUnion fun n=>Classical.not_not.mp
          (fun e=>hn (mem_iUnion.mpr ⟨n,e⟩)))
      · rintro h hm
        obtain ⟨n,hn⟩ := mem_iUnion.mp h
        exact hn (hm.mono (subset_iUnion (fun n=>Section (H n) x∩U) n))
    rw [he]
    exact MeasurableSet.iUnion fun n=>ih n hU

end InvariantsUniversality.BorelCategory

#print axioms InvariantsUniversality.BorelCategory.measurableSet_largeParameters
