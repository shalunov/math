import IU482Sum
import IU482EZero
import IU482Harmonic
import IU481PotentialInterface
import IU481Cantor
import DJKEmbedding
import IUEndModel1873ActualLabelledCountableProductAndFSClassification

/-!
The stage argument uses the frozen potential-rank definitions. The only
lemma used from IU481Cantor is countable_iff_lt_omega_one. The actual stage
producer is joined in IU482HighTargets.
-/

namespace InvariantsUniversality.Chapter4.HighTargets

open Set Ordinal PrimeExtension HighSources HomogeneousHost EndModel
open InvariantsUniversality.Chapter4.Interval (FS LadderSystem fsBorel fsStandard)

universe v u w

/-- A reduction to a hyperfinite equivalence relation on a standard Borel space.
The finite-stage definition is exactly the one in DJKEmbedding. -/
def EssentiallyHyperfinite.{s,t} {X : Type s} [MeasurableSpace X]
    (D : X → X → Prop) : Prop :=
  ∃ (Y : Type t) (_m : MeasurableSpace Y), StandardBorelSpace Y ∧
    ∃ F : Setoid Y, DJK.Hyperfinite F ∧ Reduces D F.r

/-- Restrict to the left, embed the hyperfinite target into E₀, then classify
by the countable diagram of all finite flips. -/
theorem sum_not_essentially_hyperfinite {X : Type} [MeasurableSpace X]
    (F : X → X → Prop) (hn : HarmonicNonclassifiable) :
    ¬ EssentiallyHyperfinite.{0,u} (sumRel harmonic.r F) := by
  rintro ⟨Y, m, hY, E, he, red⟩
  obtain ⟨g, mg, _, eg⟩ := DJK.exists_borel_embedding_eZero_of_hyperfinite E he
  have toZero : Reduces E.r TauCeti.eZero.r := ⟨g, mg, eg⟩
  obtain ⟨f, mf, ef⟩ := ((left_reduces harmonic.r F).trans red).trans toZero
  exact hn (original1873_pull_classifier f mf ef eZero_classifiable)

/-- A classifier for the very stage on the right would pull back to the left. -/
theorem harmonic_not_fs (L : LadderSystem.{0}) (η : Ordinal.{0})
    (hn : HarmonicNonclassifiable) : ¬ Reduces harmonic.r (FS L η).rel := by
  rintro ⟨f, mf, ef⟩
  exact hn (original1873_pull_classifier f mf ef (original1873_actual_FS_classifiable L η))

/-- Copy the usual Cantor presentation into any universe. Its topology is
transported by a homeomorphism. The rank calculation uses continuous preimage. -/
theorem harmonic_potential {a : Ordinal.{0}}
    (h : PrimePi a {p : StreamSpace × StreamSpace | harmonic.r p.1 p.2}) :
    PotentialPolishPi.{0,v} harmonic.r a := by
  have : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Function.Injective Bool.toNat by decide)).polishSpace
  let Z := ULift.{v} StreamSpace
  have pz : PolishSpace Z := Homeomorph.ulift.isClosedEmbedding.polishSpace
  let R (x y : Z) := harmonic.r x.down y.down
  have eq : Equivalence R :=
    ⟨fun x => harmonic.refl x.down, fun e => harmonic.symm e, fun e d => harmonic.trans e d⟩
  let d (p : Z × Z) : StreamSpace × StreamSpace := (p.1.down, p.2.down)
  have cd : Continuous d :=
    (continuous_uliftDown.comp continuous_fst).prodMk (continuous_uliftDown.comp continuous_snd)
  exact ⟨Z, inferInstance, inferInstance, pz, inferInstance, R, eq, PrimePi.preimage h cd,
    ULift.up, measurable_up, fun _ _ => Iff.rfl⟩

/-- Any reduction to a low rank presentation would restrict along the right injection.
The graph is promoted from the requested rank to the rank of the obstruction. -/
theorem sum_outside {X : Type} [MeasurableSpace X] {Y : Type} [MeasurableSpace Y]
    (E : X → X → Prop) {F : Y → Y → Prop} {ξ a : Ordinal.{0}}
    (le : ξ ≤ a) (bad : ¬ PotentialPolishPi.{0,v} F a) :
    ¬ PotentialPolishPi.{0,v} (sumRel E F) ξ := by
  rintro ⟨Z, t, m, p, b, R, eR, hR, f, mf, ef⟩
  apply bad
  exact ⟨Z, t, m, p, b, R, eR, PrimePi.mono hR le, f ∘ Sum.inr, mf.comp measurable_inr,
    fun x y => ef (.inr x) (.inr y)⟩

theorem fs_not_harmonic (L : LadderSystem.{0}) (η : Ordinal.{0}) {a q : Ordinal.{0}}
    (le : q ≤ a) (bad : ¬ PotentialPolishPi.{0,v} (FS L η).rel a)
    (h : PrimePi q {p : StreamSpace × StreamSpace | harmonic.r p.1 p.2}) :
    ¬ Reduces (FS L η).rel harmonic.r := by
  rintro ⟨f, mf, ef⟩
  obtain ⟨Z, t, m, p, b, R, eR, hR, g, mg, eg⟩ :=
    harmonic_potential.{v} (PrimePi.mono h le)
  exact bad ⟨Z, t, m, p, b, R, eR, hR, g ∘ f, mg.comp mf,
    fun x y => (ef x y).trans (eg (f x) (f y))⟩

/-- The independent stage producer has no reference to harmonic sums or disjoint unions. -/
def StageProducer (L : LadderSystem.{0}) : Prop :=
  ∀ a : Ordinal.{0}, 1 ≤ a → Countable (Iio a) → HighAnchor.{v} L a

/-- One stage, one sum and all three conclusions. The universes of candidate
Polish presentations, hyperfinite targets, and arbitrary measurable targets
are independent. -/
def HighTargetsAt (L : LadderSystem.{0}) (ξ : Ordinal.{0}) : Prop :=
  ∃ η : Ordinal.{0}, Countable (Iio η) ∧
    let J := FS L η
    let X := StreamSpace ⊕ J.carrier
    let D := sumRel harmonic.r J.rel
    StandardBorelSpace X ∧ Equivalence D ∧ MeasurableSet {p : X × X | D p.1 p.2} ∧
    Reduces harmonic.r D ∧ Reduces J.rel D ∧
    (¬ Reduces harmonic.r J.rel) ∧ (¬ Reduces J.rel harmonic.r) ∧
    (¬ PotentialPolishPi.{0,v} D ξ) ∧
    (¬ EssentiallyHyperfinite.{0,u} D) ∧ NoPrimeTarget.{0,w} D

theorem high_targets_of_stage (hn : HarmonicNonclassifiable)
    (L : LadderSystem.{0}) (produce : StageProducer.{v} L)
    (ξ : Ordinal.{0}) (hξ : 1 ≤ ξ) (hc : Countable (Iio ξ)) :
    HighTargetsAt.{v,u,w} L ξ := by
  have hb := harmonic_borel
  obtain ⟨q, hq, hqc, hgraph⟩ := PrimePi.allBorel hb
  have cq : Countable (Iio q) := (countable_iff_lt_omega_one q).mpr hqc
  have pos : 1 ≤ max ξ q := by
    simpa only [max_self] using max_le_max hξ hq
  have cnt : Countable (Iio (max ξ q)) := by
    rcases le_total ξ q with le | le
    · rwa [max_eq_right le]
    · rwa [max_eq_left le]
  obtain ⟨η, cη, bad⟩ := produce (max ξ q) pos cnt
  have left := harmonic_not_fs L η hn
  have right := fs_not_harmonic L η (le_max_right ξ q) bad hgraph
  have : StandardBorelSpace (FS L η).carrier := fsStandard L η
  exact ⟨η, cη, sum_standard _ _, sum_equivalence harmonic.iseqv (FS L η).equiv,
    sum_borel _ _ hb (fsBorel L η), left_reduces _ _, right_reduces _ _, left, right,
    sum_outside _ (le_max_left ξ q) bad, sum_not_essentially_hyperfinite _ hn,
    sum_noPrimeTarget left right⟩

end InvariantsUniversality.Chapter4.HighTargets
