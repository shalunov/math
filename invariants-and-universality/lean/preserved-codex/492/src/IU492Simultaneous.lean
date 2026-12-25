import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.GDelta.Basic
import Mathlib.Tactic.Choose

open Set Function Filter MeasureTheory

namespace InvariantsUniversality.PrimeExtension

/-- Restrict a prescribed large set using the matching typical classes,
then choose just one copy with all the original properties P. -/
theorem simultaneous_copy492 {C : Type*} [MeasurableSpace C] [TopologicalSpace C]
    (μ : Measure C) (P : (C → C) → Prop)
    (copy : ∀ A : Set C, MeasurableSet A → (¬ IsMeagre A ∨ 0 < μ A) →
      ∃ e : C → C, Continuous e ∧ Injective e ∧ range e ⊆ A ∧ P e)
    {ι : Type*} [Countable ι] {Y : ι → Type*}
    (H : ∀ i, Setoid (Y i)) (f : ∀ i, C → Y i)
    (h : ∀ i, (∃ z, MeasurableSet {x | (H i).r (f i x) (f i z)} ∧
                        {x | (H i).r (f i x) (f i z)} ∈ ae μ) ∧
              (∃ z, MeasurableSet {x | (H i).r (f i x) (f i z)} ∧
                        {x | (H i).r (f i x) (f i z)} ∈ residual C))
    (A : Set C) (mA : MeasurableSet A) (large : ¬ IsMeagre A ∨ 0 < μ A) :
    ∃ e : C → C, Continuous e ∧ Injective e ∧ range e ⊆ A ∧ P e ∧
      ∀ i x y, (H i).r (f i (e x)) (f i (e y)) := by
  suffices ∃ B : Set C, MeasurableSet B ∧ (¬ IsMeagre (A ∩ B) ∨ 0 < μ (A ∩ B)) ∧
      ∀ i x, x ∈ B → ∀ y, y ∈ B → (H i).r (f i x) (f i y) by
    obtain ⟨B,mB,b,hB⟩ := this
    obtain ⟨e,ce,ie,he,pe⟩ := copy _ (mA.inter mB) b
    exact ⟨e,ce,ie,he.trans inter_subset_left,pe,
      fun i x y => hB i _ (he ⟨x,rfl⟩).2 _ (he ⟨y,rfl⟩).2⟩
  have meet (l : Filter C) [CountableInterFilter l]
      (hl : ∀ i, ∃ z, MeasurableSet {x | (H i).r (f i x) (f i z)} ∧
                       {x | (H i).r (f i x) (f i z)} ∈ l) :
      ∃ B : Set C, MeasurableSet B ∧ B ∈ l ∧
        ∀ i x, x ∈ B → ∀ y, y ∈ B → (H i).r (f i x) (f i y) := by
    choose z m hz using hl
    refine ⟨⋂ i, {x | (H i).r (f i x) (f i (z i))},
      MeasurableSet.iInter m,countable_iInter_mem.mpr hz,?_⟩
    intro i x hx y hy
    exact (H i).trans (mem_iInter.mp hx i) ((H i).symm (mem_iInter.mp hy i))
  rcases large with hc | hp
  · obtain ⟨B,mB,b,hB⟩ := meet (residual C) (fun i => (h i).2)
    refine ⟨B,mB,.inl ?_,hB⟩
    intro hn
    apply hc
    exact mem_of_superset (inter_mem (show (A ∩ B)ᶜ ∈ residual C from hn) b)
      (fun _ hx ha => hx.1 ⟨ha,hx.2⟩)
  · obtain ⟨B,mB,b,hB⟩ := meet (ae μ) (fun i => (h i).1)
    refine ⟨B,mB,.inr ?_,hB⟩
    rwa [measure_inter_conull (show μ Bᶜ = 0 from b)]

#print axioms simultaneous_copy492
end InvariantsUniversality.PrimeExtension
