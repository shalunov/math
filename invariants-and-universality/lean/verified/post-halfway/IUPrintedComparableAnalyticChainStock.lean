import IUPrintedComparableCantorWitnessStock
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function MeasureTheory Filter Topology TopologicalSpace
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000

/-- An analytic chain of countable sections has countable union. The
order only has to be Borel and comparable on represented rows. -/
theorem analytic_chain_countable_union {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y]
    {A : Set (X×Y)} (hA : AnalyticSet A) (E : X→X→Prop)
    (hE : MeasurableSet {p : X×X | E p.1 p.2})
    (count : ∀ x,{y | (x,y)∈A}.Countable)
    (total : ∀ p∈A,∀ q∈A,E p.1 q.1 ∨ E q.1 p.1)
    (monotone : ∀ p∈A,∀ q∈A,E p.1 q.1→(q.1,p.2)∈A) :
    (Prod.snd '' A).Countable := by
  rw [AnalyticSet] at hA
  rcases hA with e|⟨f,hf,e⟩
  · simp [e]
  · by_contra hn
    have hLarge : ¬(range (Prod.snd ∘ f)).Countable := by
      simpa only [range_comp,e] using hn
    obtain ⟨j,hj,hInj⟩ := continuous_injective_image_witness (Prod.snd ∘ f) (continuous_snd.comp hf) hLarge
    let a (x : RealTape) := f (j x)
    let B : Set (RealTape×RealTape) := {p | E (a p.2).1 (a p.1).1}
    have hMem (x : RealTape) : a x∈A := e ▸ mem_range_self (j x)
    have hAm : Measurable (fun x=> (a x).1) := (continuous_fst.comp (hf.comp hj)).measurable
    have hB : MeasurableSet B := hE.preimage ((hAm.comp measurable_snd).prodMk (hAm.comp measurable_fst))
    have hSec (x : RealTape) : IsMeagre ((x, ·) ⁻¹' B) := by
      apply countable_realTape_meagre
      apply ((count (a x).1).preimage hInj).mono
      intro y hy
      exact monotone (a y) (hMem y) (a x) (hMem x) hy
    have hSmall : IsMeagre B := hB.baireMeasurableSet.isMeagre_of_forall_isMeagre_curry_left hSec
    have hSmall' := hSmall.preimage_of_isOpenMap (Homeomorph.prodComm RealTape RealTape).continuous
      (Homeomorph.prodComm RealTape RealTape).isOpenMap
    have hall : (univ : Set (RealTape×RealTape))⊆B ∪ (Homeomorph.prodComm RealTape RealTape) ⁻¹' B := by
      rintro ⟨x,y⟩ _
      rcases total (a y) (hMem y) (a x) (hMem x) with h|h
      · exact Or.inl h
      · exact Or.inr h
    let : PolishSpace RealTape := PolishSpace.mk
    let : PolishSpace (RealTape×RealTape) := PolishSpace.mk
    exact not_isMeagre_of_isOpen isOpen_univ ⟨(fun _=>false,fun _=>false),mem_univ _⟩
      ((hSmall.union hSmall').mono hall)

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.analytic_chain_countable_union
