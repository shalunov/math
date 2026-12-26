import IU233Forward
import IU233Converse

/-! Least-Supports.tex lines 735–765, ls:thm:resamplecollision.
The quantified observation, ambient equivalence, competitor family and
countable product reductions are the data of Trial. Both readings assert
the inclusive alternative and the simultaneous version on the same bank.
Exclusion of collapse for a reduction needs no extension assumption. -/

open Set Function Filter MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical
namespace InvariantsUniversality.Resampling.Collision

universe u v

open Ordinal

def CollapseOrAvoidance (X : ℕ → Type u) [∀ i, MeasurableSpace (X i)]
    (I : BitIdeal ℕ) (Γ : RankClass) (α : Ordinal.{0}) (L : Filter (Bank X)) : Prop :=
  (NoProperExtension I Γ α ↔ Inclusive.{u,v} X I Γ α L) ∧
  (NoProperExtension I Γ α ↔ Simultaneous.{u,v} X I Γ α L) ∧
  (∀ d : Trial.{u,v} X I Γ α, d.Reduces → ¬ OneClass L d.f d.R)

theorem printed_collapse_or_avoidance_2_3_3
    (I : BitIdeal ℕ) (proper : I.Proper) (fin : I.ContainsFinite)
    (α : Ordinal.{0}) (_pos : 1 ≤ α) (_cnt : α < ω₁) (Γ : RankClass)
    (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)] :
    ((∀ i, Nontrivial (X i)) →
      CollapseOrAvoidance.{u,v} X I Γ α (residual (Bank X))) ∧
    (∀ (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)], Separated μ →
      CollapseOrAvoidance.{u,v} X I Γ α (ae (Measure.infinitePi μ))) := by
  constructor
  · intro nt
    have iffC : NoProperExtension I Γ α ↔ Inclusive.{u,v} X I Γ α (residual (Bank X)) :=
      ⟨category_inclusive fin, category_no_extension fin⟩
    have ex (d : Trial.{u,v} X I Γ α) := d.category_exclusion proper fin
    exact ⟨iffC, ⟨fun no => simultaneous_of_inclusive (iffC.mp no) ex,
      fun h => iffC.mpr (inclusive_of_simultaneous h)⟩,ex⟩
  · intro μ _ sep
    have iffP : NoProperExtension I Γ α ↔ Inclusive.{u,v} X I Γ α (ae (Measure.infinitePi μ)) :=
      ⟨probability_inclusive μ fin sep, probability_no_extension μ fin sep⟩
    have ex (d : Trial.{u,v} X I Γ α) := d.probability_exclusion μ sep proper
    exact ⟨iffP, ⟨fun no => simultaneous_of_inclusive (iffP.mp no) ex,
      fun h => iffP.mpr (inclusive_of_simultaneous h)⟩,ex⟩

end InvariantsUniversality.Resampling.Collision
