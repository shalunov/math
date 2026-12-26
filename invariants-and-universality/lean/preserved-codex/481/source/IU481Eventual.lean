import IU481Anchor
import IUPrintedIntervalDegrees

namespace InvariantsUniversality.Chapter4.HighSources

open Set Ordinal MeasureTheory
open InvariantsUniversality.Chapter4.Interval InvariantsUniversality.PrimeExtension

universe v w

/-- A single countable threshold works for every choice of cofinal ladders. -/
theorem eventualOutside (ξ : Ordinal.{0}) (hξ : 1 ≤ ξ) (hc : Countable (Iio ξ)) :
    ∃ η : Ordinal.{0}, Countable (Iio η) ∧
      ∀ (L : LadderSystem.{0}) (a : Ordinal.{0}), Countable (Iio a) → η ≤ a →
        ¬ PotentialPolishPi.{0,w} (FS L a).rel ξ := by
  let M := defaultLadderSystem.{0}
  obtain ⟨η, hη, hbad⟩ := highAnchor.{w} M ξ hξ hc
  refine ⟨η, hη, fun L a ha le h => hbad (h.pull ?_)⟩
  exact (fsMono M a ha η le).trans (fsChangeLadders M L a ha)

variable {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
  {R : Y → Y → Prop}

/-- Use a compatible presentation of the actual target graph. -/
theorem targetRank (he : Equivalence R) (hm : MeasurableSet {p : Y × Y | R p.1 p.2}) :
    ∃ ρ : Ordinal.{0}, 1 ≤ ρ ∧ ρ < ω₁ ∧ PotentialPolishPi.{v,v} R ρ := by
  let := upgradeStandardBorel Y
  obtain ⟨ρ, hρ, hc, hr⟩ := PrimePi.allBorel hm
  exact ⟨ρ, hρ, hc, Y, inferInstance, inferInstance, inferInstance, inferInstance,
    R, he, hr, id, measurable_id, fun _ _ => Iff.rfl⟩

/-- Both obstructions hold at the same stage. The target of a putative
potential reduction may live in a universe different from that of Y. -/
theorem eventualObstructions (he : Equivalence R) (hm : MeasurableSet {p : Y × Y | R p.1 p.2})
    (ξ : Ordinal.{0}) (hξ : 1 ≤ ξ) (hc : Countable (Iio ξ)) :
    ∃ η : Ordinal.{0}, Countable (Iio η) ∧
      ∀ (L : LadderSystem.{0}) (a : Ordinal.{0}), Countable (Iio a) → η ≤ a →
        (¬ Chapter1.Reduces (FS L a).rel R) ∧
        ¬ PotentialPolishPi.{0,w} (FS L a).rel ξ := by
  obtain ⟨ρ, _, hρc, hp⟩ := targetRank he hm
  let ζ := Order.succ (max ξ ρ)
  have hζ : 1 ≤ ζ := hξ.trans ((le_max_left _ _).trans (Order.le_succ _))
  have hζc : Countable (Iio ζ) := (countable_iff_lt_omega_one _).mpr
    ((Cardinal.isSuccLimit_omega 1).succ_lt
      (max_lt ((countable_iff_lt_omega_one _).mp hc) hρc))
  obtain ⟨a, ha, na⟩ := eventualOutside.{v} ζ hζ hζc
  obtain ⟨b, hb, nb⟩ := eventualOutside.{w} ζ hζ hζc
  refine ⟨max a b, ?_, fun L c hcc hle => ?_⟩
  · exact (countable_iff_lt_omega_one _).mpr
      (max_lt ((countable_iff_lt_omega_one _).mp ha) ((countable_iff_lt_omega_one _).mp hb))
  · obtain ⟨ac, bc⟩ := max_le_iff.mp hle
    exact ⟨fun h => na L c hcc ac ((hp.mono ((le_max_right ξ ρ).trans
      (Order.le_succ _))).pull h), fun h => nb L c hcc bc
        (h.mono ((le_max_left ξ ρ).trans (Order.le_succ _)))⟩

/-- Countable powers in the conclusion are cofinal among countable heights. -/
theorem countablePowerAbove (a : Ordinal.{0}) (ha : Countable (Iio a)) :
    a ≤ ω ^ a ∧ 0 < ω ^ a ∧ Countable (Iio (ω ^ a)) := by
  refine ⟨right_le_opow a one_lt_omega0, opow_pos _ omega0_pos, ?_⟩
  have h := (countable_iff_lt_omega_one _).mp ha
  apply (countable_iff_lt_omega_one _).mpr
  rw [← Cardinal.ord_aleph, ← Cardinal.succ_aleph0, ← Cardinal.card_le_iff] at h ⊢
  exact (card_opow_le ω a).trans (max_le le_rfl (max_le card_omega0.le h))

end InvariantsUniversality.Chapter4.HighSources
