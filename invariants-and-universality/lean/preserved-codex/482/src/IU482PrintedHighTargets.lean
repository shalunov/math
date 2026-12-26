import IU482HighTargets
import IU482HarmonicNotScott

namespace InvariantsUniversality.Chapter4.HighTargets

open HomogeneousHost MarkedFreeze

universe v u w

/-- The finite harmonic total and G12's real series use the same coordinates. -/
theorem harmonic_iff_harmonicE2 (x y : ℕ → Bool) :
    harmonic.r x y ↔ G12.harmonicE2 x y := by
  simpa only [G12.harmonicE2, ne_eq, ite_not] using harmonic_iff_summable x y

theorem harmonic_not_scottClassifiable : ¬ Scott.Classifiable harmonic :=
  G12.harmonicE2_not_scottClassifiable harmonic harmonic_iff_harmonicE2

/-- Proposition 4.8.2 (High targets). -/
theorem printed_high_targets_4_8_2 : PrintedHighTargets.{v,u,w} :=
  high_targets_conditional.{v,u,w} harmonic_not_scottClassifiable

end InvariantsUniversality.Chapter4.HighTargets
