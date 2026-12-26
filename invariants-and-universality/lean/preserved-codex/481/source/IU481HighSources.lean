import IU481Eventual
import IUChapter4ClosedOrdinalCorollariesStock

namespace InvariantsUniversality.Chapter4.HighSources

open Set Ordinal MeasureTheory
open InvariantsUniversality.Chapter4.Interval InvariantsUniversality.Chapter4.FiberTests

universe v w

variable {Y : Type v} [MeasurableSpace Y] {R : Chapter1.Relation Y}

/-- Pull a homomorphism back along one reduction, then move the whole copy
in its fiber across both reductions. -/
theorem fullFiberTransport {A B : Code}
    (iAB : Chapter1.Reduces A.rel B.rel) (iBA : Chapter1.Reduces B.rel A.rel)
    (h : AllHomomorphismsForce B.rel R B.rel) : AllHomomorphismsForce A.rel R A.rel := by
  obtain ⟨i, mi, ei⟩ := iAB
  obtain ⟨j, mj, ej⟩ := iBA
  intro f hf
  have hj : Homomorphism B.rel R (f ∘ j) :=
    ⟨hf.1.comp mj, fun x y e => hf.2 _ _ ((ej x y).mp e)⟩
  obtain ⟨x, g, mg, eg⟩ := h (f ∘ j) hj
  let q (y : A.carrier) : Chapter1.pointClass (Kernel R f) (j x) :=
    ⟨j (g (i y)).val, (g (i y)).property⟩
  refine ⟨j x, q, (mj.comp (measurable_subtype_coe.comp (mg.comp mi))).subtype_mk, ?_⟩
  intro y z
  exact (ei y z).trans ((eg (i y) (i z)).trans (ej (g (i y)).val (g (i z)).val))

variable [StandardBorelSpace Y]

/-- The chosen spaced ladder and the given ladder give the same test. -/
theorem fsLeadingPower (L : LadderSystem.{0}) {a : Ordinal.{0}}
    (hc : Countable (Iio a)) (ha : 0 < a) (hEq : Equivalence R)
    (hB : MeasurableSet {p : Y × Y | R p.1 p.2}) :
    AllHomomorphismsForce (FS L a).rel R (FS L a).rel ↔
    ¬ Chapter1.Reduces (FS L (ω ^ Ordinal.log ω a)).rel R := by
  let M := instantiatedPrintedIntervalTheorem a hc
  let b := ω ^ Ordinal.log ω a
  have hb : Countable (Iio b) := countableOrdinalDown hc (opow_log_le_self ω ha.ne')
  have i : Chapter1.Reduces (FS L a).rel (FS M.L a).rel := fsChangeLadders L M.L a hc
  have j : Chapter1.Reduces (FS M.L a).rel (FS L a).rel := fsChangeLadders M.L L a hc
  have ib : Chapter1.Reduces (FS L b).rel (FS M.L b).rel := fsChangeLadders L M.L b hb
  have jb : Chapter1.Reduces (FS M.L b).rel (FS L b).rel := fsChangeLadders M.L L b hb
  have hA : AnalyticBorelGraph R := by
    let := upgradeStandardBorel Y
    exact hB.analyticSet
  have lead := (printed_powers_of_omega_4_3_2 M hc ha).2.2.2.1 Y R hEq hA
  constructor
  · intro h k
    exact lead.mp (fullFiberTransport j i h) (jb.trans k)
  · intro h
    exact fullFiberTransport i j (lead.mpr (fun k => h (ib.trans k)))

theorem primeAtPower (L : LadderSystem.{0}) {a β : Ordinal.{0}}
    (hc : Countable (Iio a)) (ha : 0 < a) (hp : a = ω ^ β) (hEq : Equivalence R)
    (hB : MeasurableSet {p : Y × Y | R p.1 p.2})
    (h : ¬ Chapter1.Reduces (FS L a).rel R) :
    AllHomomorphismsForce (FS L a).rel R (FS L a).rel := by
  apply (fsLeadingPower L hc ha hEq hB).mpr
  have e : ω ^ Ordinal.log ω a = a := by rw [hp, Ordinal.log_opow one_lt_omega0]
  rw [e]
  exact h

/-- A reduction witnesses nonconstancy on every full subspace. Conversely
a homomorphism nonconstant on each such subspace rules out every full fiber. -/
theorem reduction_iff_nonconstantOnFull (L : LadderSystem.{0})
    {a β : Ordinal.{0}} (hc : Countable (Iio a)) (ha : 0 < a) (hp : a = ω ^ β)
    (hEq : Equivalence R) (hB : MeasurableSet {p : Y × Y | R p.1 p.2}) :
    Chapter1.Reduces (FS L a).rel R ↔
    ∃ f : (FS L a).carrier → Y, Homomorphism (FS L a).rel R f ∧
      ∀ B : Set (FS L a).carrier, Chapter1.Reduces (FS L a).rel
        (Chapter1.restrictRel (FS L a).rel B) → ∃ x ∈ B, ∃ y ∈ B, ¬ R (f x) (f y) := by
  classical
  constructor
  · rintro ⟨f, mf, ef⟩
    refine ⟨f, ⟨mf, fun x y => (ef x y).mp⟩, ?_⟩
    rintro B ⟨g, _, eg⟩
    by_contra hn
    apply positiveFS_not_reduces_trivial L hc
    refine ⟨fun _ => (), measurable_const, fun x y => ⟨fun _ => trivial, fun _ => ?_⟩⟩
    apply (eg x y).mpr
    apply (ef (g x).val (g y).val).mpr
    exact Classical.byContradiction fun h => hn ⟨_, (g x).property, _, (g y).property, h⟩
  · rintro ⟨f, hf, hnc⟩
    by_contra h
    obtain ⟨x, hx⟩ := primeAtPower L hc ha hp hEq hB h f hf
    obtain ⟨y, hy, z, hz, hne⟩ := hnc _ hx
    exact hne (hEq.trans (hEq.symm (show R (f x) (f y) from hy)) (show R (f x) (f z) from hz))

/-- High sources, Corollary 4.8.1. The same countable threshold works for
all ladders and both conclusions hold at the very same power. -/
theorem printed_high_sources_4_8_1 (he : Equivalence R)
    (hm : MeasurableSet {p : Y × Y | R p.1 p.2})
    (ξ : Ordinal.{0}) (hξ : 1 ≤ ξ) (hc : Countable (Iio ξ)) :
    ∃ η : Ordinal.{0}, Countable (Iio η) ∧
      ∀ (L : LadderSystem.{0}) (a : Ordinal.{0}), Countable (Iio a) → η ≤ a → 0 < a →
      (∃ β : Ordinal.{0}, a = ω ^ β) →
        AllHomomorphismsForce (FS L a).rel R (FS L a).rel ∧
        ¬ PotentialPolishPi.{0,w} (FS L a).rel ξ := by
  obtain ⟨η, hη, hn⟩ := eventualObstructions.{v,w} he hm ξ hξ hc
  refine ⟨η, hη, ?_⟩
  rintro L a ha le pos ⟨β, eq⟩
  obtain ⟨nr, np⟩ := hn L a ha le
  exact ⟨primeAtPower L ha pos eq he hm nr, np⟩

/-- The range of powers asserted in the corollary is nonempty above every
countable prescribed lower bound. -/
theorem high_sources_cofinal (he : Equivalence R)
    (hm : MeasurableSet {p : Y × Y | R p.1 p.2})
    (ξ : Ordinal.{0}) (hξ : 1 ≤ ξ) (hc : Countable (Iio ξ))
    (b : Ordinal.{0}) (hb : Countable (Iio b)) :
    ∃ β : Ordinal.{0}, Countable (Iio β) ∧ b ≤ ω ^ β ∧ 0 < ω ^ β ∧
      Countable (Iio (ω ^ β)) ∧ ∀ L : LadderSystem.{0},
        AllHomomorphismsForce (FS L (ω ^ β)).rel R (FS L (ω ^ β)).rel ∧
        ¬ PotentialPolishPi.{0,w} (FS L (ω ^ β)).rel ξ := by
  obtain ⟨η, hη, hs⟩ := printed_high_sources_4_8_1.{v,w} he hm ξ hξ hc
  have hβ : Countable (Iio (max b η)) :=
    (countable_iff_lt_omega_one _).mpr (max_lt ((countable_iff_lt_omega_one _).mp hb)
      ((countable_iff_lt_omega_one _).mp hη))
  obtain ⟨le, pos, count⟩ := countablePowerAbove _ hβ
  exact ⟨max b η, hβ, (le_max_left _ _).trans le, pos, count, fun L =>
    hs L _ count ((le_max_right _ _).trans le) pos ⟨_, rfl⟩⟩

end InvariantsUniversality.Chapter4.HighSources
