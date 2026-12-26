import IU482HighTargets

open InvariantsUniversality InvariantsUniversality.Chapter4
open HighTargets HighSources HomogeneousHost
open InvariantsUniversality.Chapter4.Interval (LadderSystem)
open Set
open scoped ENNReal

set_option pp.universes true in
#check high_targets_assembly

#print harmonic
#print HarmonicNonclassifiable
#print RealSummabilityDonor
#print ClosedPartialSums
#print StageProducer
#print HighTargetsAt
#print PrintedHighTargets
#print NoPrimeTarget
#print EssentiallyHyperfinite
#print restricted
#print Reduces
#print PotentialPolishPi
#print HighAnchor
#check HighSources.highAnchor
#check EndModel.original1873_actual_FS_classifiable
#check DJK.exists_borel_embedding_eZero_of_hyperfinite
#check PrimeExtension.PrimePi.allBorel
#check PrimeExtension.PrimePi.mono
#check harmonic_iff_summable
#check harmonic_fsigma
#check harmonic_pi_three
#check harmonic_borel
#check sum_noPrimeTarget
#check high_targets_of_stage
#check high_targets_assembly
#check high_targets_conditional
#check high_targets_of_real_donor

universe v u w

example (x y : ℕ → Bool) :
    harmonic.r x y ↔
      (∑' n : ℕ, if x n ≠ y n then (1 : ℝ≥0∞) / (n + 1) else 0) < ∞ := Iff.rfl

example (L : LadderSystem.{0}) :
    ∀ ξ : Ordinal.{0}, 1 ≤ ξ → Countable (Iio ξ) → HighAnchor.{v} L ξ :=
  actual_stage_producer.{v} L

example (h : ¬ Scott.Classifiable harmonic) :
    ∀ ξ : Ordinal.{0}, 1 ≤ ξ → Countable (Iio ξ) →
      ∃ (X : Type) (_m : MeasurableSpace X), StandardBorelSpace X ∧ Nonempty X ∧
        ∃ D : X → X → Prop, Equivalence D ∧ MeasurableSet {p : X × X | D p.1 p.2} ∧
          (¬ PotentialPolishPi.{0,v} D ξ) ∧
          (¬ ∃ (Y : Type u) (_n : MeasurableSpace Y), StandardBorelSpace Y ∧
            ∃ F : Setoid Y, DJK.Hyperfinite F ∧ Reduces D F.r) ∧
          ∀ (T : Type w) [MeasurableSpace T] (G : T → T → Prop), Equivalence G →
            ∀ a b, ¬ G a b →
              ∃ f : X → T, Measurable f ∧ (∀ x y, D x y → G (f x) (f y)) ∧
                ∀ z, MeasurableSet {x | G (f x) z} ∧
                  ¬ Reduces D (restricted D {x | G (f x) z}) :=
  high_targets_conditional.{v,u,w} h
