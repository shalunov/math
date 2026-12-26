import IUGHReduction
import IUGHUpper
import IUGHPartition

/-! Completeness on any fixed uncountable standard Borel carrier, given
a bounded-degree source forest. The general reduction in IUGHReduction
also applies when the forest is locally finite with unbounded degrees. -/

open GH Set
namespace IUA11

def Sigma12Complete (S : Set Code) : Prop :=
  Sigma12 S ∧ ∀ (T : Type) [TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] (A : Set T), Sigma12 A →
      ∃ f : T → Code, Measurable f ∧ ∀ t, t ∈ A ↔ f t ∈ S

/-- The hardness witnesses must all be families of valid adjacency codes
on Y, with the exact forest, hyperfiniteness and dimension promises. -/
def ForestHardness (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (k : ℕ) : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
    (A : Set T), Sigma12 A → ∃ f : T → Code,
      Measurable f ∧ (∀ t, Good Y (f t)) ∧
      MeasurableSet {p : T × Y × Y | (graph Y (f p.1)).Adj p.2.1 p.2.2} ∧
      (∀ t, ∃ K : Exhaust (graph Y (f t)), Borels (graph Y (f t)) K) ∧
      (∀ t, (graph Y (f t)).IsAcyclic) ∧
      (∀ t, Nonempty (graph Y (f t)).LocallyFinite) ∧
      (∀ t y, ((graph Y (f t)).neighborSet y).ncard ≤ k) ∧
      (∀ t ∈ A, Dim (graph Y (f t)) 1) ∧
      (∀ t ∉ A, ¬∃ d, Dim (graph Y (f t)) d) ∧
      ∀ t, t ∈ A ↔ f t ∈ Target Y

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

theorem ForestHardness.complete {k : ℕ} (h : ForestHardness Y k) :
    Sigma12Complete (Target Y) := by
  refine ⟨target_upper Y,?_⟩
  intro T _ _ _ _ A hA
  obtain ⟨f,hf,_,_,_,_,_,_,_,_,red⟩ := h T A hA
  exact ⟨f,hf,red⟩

theorem target_complete_of_forest (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    [Uncountable Y] {G : SimpleGraph X} [G.LocallyFinite]
    {K : Exhaust G} (h : Borels G K) (acyc : G.IsAcyclic) (bad : ¬ ∃ d, Dim G d)
    {k : ℕ} (hk : ∀ x, (G.neighborSet x).ncard ≤ k) :
    Sigma12Complete (Target Y) ∧ ForestHardness Y k := by
  suffices hard : ForestHardness Y k from ⟨hard.complete,hard⟩
  let e : Y ≃ᵐ Par × X :=
    PolishSpace.measurableEquivOfNotCountable not_countable (forest_product_large acyc bad)
  intro T _ _ _ _ A hA
  obtain ⟨C,f,red⟩ := forest_reduction_on h acyc bad hA e
  exact ⟨f,red.codes,red.valid,red.adjacency,red.hyperfinite,red.forest,red.locallyFinite,
    red.degree k hk,red.positive,red.negative,red.target_iff hk⟩

end IUA11
