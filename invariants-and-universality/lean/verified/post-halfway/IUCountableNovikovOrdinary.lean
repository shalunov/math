import IUCountableNovikovCantor

open Set Function Filter MeasureTheory MeasurableSpace Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

universe u v

/-- Analytic images under an actual Borel map. The analytic witness is
pulled through the map on its full Polish Baire domain. -/
theorem analytic_image_measurable {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {Y : Type v} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {A : Set X} (hA : AnalyticSet A)
    {e : X→Y} (me : Measurable e) : AnalyticSet (e '' A) := by
  rw [AnalyticSet] at hA
  rcases hA with rfl|⟨f,hf,rfl⟩
  · rw [image_empty]
    exact analyticSet_empty
  · let : PolishSpace BaireTape := PolishSpace.mk
    simpa only [image_univ,range_comp] using
      (MeasurableSet.univ.analyticSet_image (me.comp hf.measurable) :
        AnalyticSet ((e∘f) '' (Set.univ : Set BaireTape)))

/-- Ordinary countable Novikov separation (Saint-Raymond, Lemma 2).
All sets are actual analytic subsets of the given Polish space and no
Borel codes, compact decomposition, or ordinal bounds are inputs. -/
theorem countable_analytic_novikov {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : ℕ→Set X) (ana : ∀ j,AnalyticSet (A j))
    (no : (⋂ j,A j)=∅) :
    ∃ B : ℕ→Set X,(∀ j,MeasurableSet (B j)) ∧ (∀ j,A j⊆B j) ∧ (⋂ j,B j)=∅ := by
  obtain ⟨e,me,he⟩ : ∃ e : X→Cantor,Measurable e ∧ Injective e :=
    measurable_injection_nat_bool_of_countablySeparated X
  let C (j : ℕ) := e '' A j
  have hC (j : ℕ) : AnalyticSet (C j) := analytic_image_measurable (ana j) me
  have noC : (⋂ j,C j)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_iInter.mp hy 0
    have all : x∈⋂ j,A j := by
      apply mem_iInter.mpr
      intro j
      obtain ⟨z,hz,eq⟩ := mem_iInter.mp hy j
      rwa [he eq] at hz
    rw [no] at all
    exact all
  obtain ⟨B,mB,inc,nb⟩ := countable_analytic_novikov_cantor C hC noC
  refine ⟨fun j=>e ⁻¹' B j,fun j=>(mB j).preimage me,
    fun j x hx=>(inc j) ⟨x,hx,rfl⟩,?_⟩
  rw [← preimage_iInter,nb,preimage_empty]

end InvariantsUniversality.CountableNovikov
