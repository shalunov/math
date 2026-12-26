import IU481Cantor
import IU481Limit
import IU481Category

namespace InvariantsUniversality.Chapter4.HighSources

open Set Ordinal
open InvariantsUniversality.Chapter4.Interval InvariantsUniversality.PrimeExtension

universe u v w

theorem PotentialPolishPi.pull {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] {R : X → X → Prop} {E : Y → Y → Prop}
    {ξ : Ordinal.{0}} (h : PotentialPolishPi.{v,w} E ξ) (red : Chapter1.Reduces R E) :
    PotentialPolishPi.{u,w} R ξ := by
  obtain ⟨Z, t, m, p, b, Q, e, hQ, g, mg, eg⟩ := h
  obtain ⟨f, mf, ef⟩ := red
  exact ⟨Z, t, m, p, b, Q, e, hQ, g ∘ f, mg.comp mf,
    fun x y => (ef x y).trans (eg (f x) (f y))⟩

theorem PotentialPolishPi.mono {X : Type u} [MeasurableSpace X] {R : X → X → Prop}
    {ξ ζ : Ordinal.{0}} (h : PotentialPolishPi.{u,w} R ξ) (le : ξ ≤ ζ) :
    PotentialPolishPi.{u,w} R ζ := by
  obtain ⟨Z, t, m, p, b, Q, e, hQ, f, mf, ef⟩ := h
  exact ⟨Z, t, m, p, b, Q, e, PrimePi.mono hQ le, f, mf, ef⟩

/-- Iteration of the row construction assigns a bounded FS degree to each test. -/
theorem Iter.code (L : LadderSystem.{0}) {s : Set PrimeExtension.Cantor} (h : Iter s) :
    LimitCode L s := by
  induction h with
  | cell hc => exact limitCode_clopen L hc
  | lim t _ he ih => exact limitCode_limit L t ih he

/-- Direct special case of the two external existence theorems needed for §4.8.1.
The witness is a Borel equivalence relation on a nonempty Polish space. Its
reduction to the indicated countable stage and its potential-rank obstruction
are proved for that very same relation. -/
theorem highWitness (L : LadderSystem.{0}) (ξ : Ordinal.{0})
    (hξ : 1 ≤ ξ) (hc : Countable (Iio ξ)) :
    ∃ (G : Type) (_t : TopologicalSpace G) (_m : MeasurableSpace G),
      PolishSpace G ∧ BorelSpace G ∧ Nonempty G ∧
      ∃ R : G → G → Prop, Equivalence R ∧ MeasurableSet {p : G × G | R p.1 p.2} ∧
        (¬ PotentialPolishPi.{0,v} R ξ) ∧
        ∃ η : Ordinal.{0}, Countable (Iio η) ∧ Chapter1.Reduces R (FS L η).rel := by
  obtain ⟨s, hs, hbad⟩ := hardTest ξ hξ hc
  obtain ⟨G, t, m, p, b, ne, R, η, hη, red, T, ct, test⟩ := (hs.code L).realize
  have hr : Reads R (FS L η) := red
  exact ⟨G, t, m, p, b, ne, R, hr.equivalence, hr.borel (fsBorel L η),
    fun hp => hbad (potential_section T ct test hp), η, hη, red⟩

theorem highAnchor (L : LadderSystem.{0}) (ξ : Ordinal.{0})
    (hξ : 1 ≤ ξ) (hc : Countable (Iio ξ)) : HighAnchor.{v} L ξ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hbad, η, hη, red⟩ := highWitness.{v} L ξ hξ hc
  exact ⟨η, hη, fun hp => hbad (hp.pull red)⟩

end InvariantsUniversality.Chapter4.HighSources
