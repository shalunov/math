import IU482Structural
import IU481Anchor

/-!
Conditional assembly for High targets, transfinite.tex lines 2104–2125.
Reserve the name printed_high_targets_4_8_2 for an unconditional proof.
-/

namespace InvariantsUniversality.Chapter4.HighTargets

open Set HighSources HomogeneousHost
open InvariantsUniversality.Chapter4.Interval (LadderSystem defaultLadderSystem)

universe v u w

/-- The sole original stage producer, with no further input. -/
theorem actual_stage_producer (L : LadderSystem.{0}) : StageProducer.{v} L :=
  highAnchor.{v} L

/-- All conclusions on the same explicit sum. The sole remaining input
is native Scott nonclassification of the literal harmonic setoid. -/
theorem high_targets_assembly
    (hn : ¬ Scott.Classifiable harmonic)
    (L : LadderSystem.{0}) (ξ : Ordinal.{0}) (hξ : 1 ≤ ξ) (hc : Countable (Iio ξ)) :
    HighTargetsAt.{v,u,w} L ξ :=
  high_targets_of_stage hn L (actual_stage_producer.{v} L) ξ hξ hc

/-- The unnumbered existential statement, with the ladder chosen internally. -/
def PrintedHighTargets : Prop :=
  ∀ ξ : Ordinal.{0}, 1 ≤ ξ → Countable (Iio ξ) →
    ∃ (X : Type) (_m : MeasurableSpace X), StandardBorelSpace X ∧ Nonempty X ∧
      ∃ D : X → X → Prop, Equivalence D ∧ MeasurableSet {p : X × X | D p.1 p.2} ∧
        (¬ PotentialPolishPi.{0,v} D ξ) ∧ (¬ EssentiallyHyperfinite.{0,u} D) ∧
        NoPrimeTarget.{0,w} D

/-- The printed implication with the harmonic input still visible.
No assertion of this input is made in this file. -/
theorem high_targets_conditional
    (hn : ¬ Scott.Classifiable harmonic) :
    PrintedHighTargets.{v,u,w} := by
  intro ξ hξ hc
  let L := defaultLadderSystem.{0}
  obtain ⟨η, _, s, e, b, _, _, _, _, high, nh, np⟩ :=
    high_targets_assembly.{v,u,w} hn L ξ hξ hc
  exact ⟨StreamSpace ⊕ (Interval.FS L η).carrier, inferInstance, s,
    ⟨Sum.inl fun _ => false⟩, sumRel harmonic.r (Interval.FS L η).rel,
    e, b, high, nh, np⟩

/-- A consumer interface for an external nonclassification proof stated using the
real summability criterion. The premise is universally quantified over setoids. -/
def RealSummabilityDonor : Prop :=
  ∀ E : Setoid (ℕ → Bool),
    (∀ x y, E.r x y ↔
      Summable (fun n : ℕ => if x n ≠ y n then (1 : ℝ) / (n + 1) else 0)) →
    ¬ Scott.Classifiable E

theorem high_targets_of_real_donor (donor : RealSummabilityDonor) :
    PrintedHighTargets.{v,u,w} :=
  high_targets_conditional (donor harmonic harmonic_iff_summable)

end InvariantsUniversality.Chapter4.HighTargets
