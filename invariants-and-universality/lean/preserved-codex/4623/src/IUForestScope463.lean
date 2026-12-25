import IUForestRules463
import IUPrintedForestCutDecisionFusedStock
import IUPrintedCorpusTerminalChartStock

/-! Corollary 4.6.3 on the printed forest. This file identifies the
literal product statement and applies the interval and rule calculations.
The final module supplies the common map directly from Theorem 4.6.1. -/

universe u v w z s
namespace InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec
open Set MeasureTheory Ordinal Order
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section

variable {M : Type v} {N : Type w} {R : Type z} {Y : R → Type s}
  [∀ r, MeasurableSpace (Y r)]
  (G : PrintedForestDiagramSpec.{u,v} M) (L : LadderSystem.{u})
  (F : N → Finset M) (S T : R → Set N) (H : ∀ r, Chapter1.Relation (Y r))

/-- Exactly the address convention of the public Theorem 4.6.1. -/
def AddressTails : Prop :=
  ∀ m (r : Rank (G.height m)) (h : IsSuccLimit r.val) n,
    ∃ q : Ordinal.{u}, ∃ d : ℕ,
      ((G.ladder m).stages r.val h n).val = ω*q + ((3*(d+1) : ℕ) : Ordinal.{u})

/-- Use the given diagrams, including their original address and word
choices, in the public interval API. No new choice of ladders is made. -/
def coordinateData (ht : G.AddressTails)
    (hw : ∀ m, PrintedWidthTwo (L:=G.ladder m) (G.height m)) (m : M) :
    InstantiatedPrintedIntervalTheorem (G.height m) where
  L := G.ladder m
  schedule := G.schedule m
  finiteTails := ht m
  spacing := by
    intro r s hr hs i j hij
    let R : Rank (G.height m) :=
      ⟨((G.ladder m).stages r.val hr i).val, lt_trans (show ((G.ladder m).stages r.val hr i).val < r.val from ((G.ladder m).stages r.val hr i).property) r.property⟩
    let S : Rank (G.height m) :=
      ⟨((G.ladder m).stages s.val hs j).val, lt_trans (show ((G.ladder m).stages s.val hs j).val < s.val from ((G.ladder m).stages s.val hs j).property) s.property⟩
    exact hw m R S ⟨⟨r, hr, i, rfl⟩⟩ ⟨⟨s, hs, j, rfl⟩⟩ hij
  initial := fun _ h₀ h₁ => printedRawInitialDegree h₀ h₁ (G.count m) (G.schedule m)
  interval := fun _ _ x h h₀ h₁ => printedRawIntervalDegree (G.count m) (G.schedule m) x h h₀ h₁
  fixedRaw := fun _ _ x h h₀ h₁ => literalFixedPrefixIntervalDegree (G.count m) (G.schedule m) x h h₀ h₁
  generic := goodRawPrefixesComeager (L := G.ladder m) (G.count m) (G.diagram m)
  upper := wholePrefixClassUpper (G.ladder m) (G.count m) (G.diagram m)
  zero := fun _ => zeroIntervalTrivial (L := G.ladder m) (G.count m) (G.diagram m)

def PermittedKernels (K : N → Chapter1.Relation G.Space) : Prop :=
  Chapter1.AnalyticCoarsenings (G.Prefix G.height) K ∧
  (∀ i, G.Supports (↑(F i) : Set M) (K i)) ∧ Chapter1.satisfiesKernelRules S T H K

def HasCoordinateCopy (K : N → Chapter1.Relation G.Space) (U : Set N) (b : G.Cut) : Prop :=
  ∃ (p : G.Space) (r : ForestSource L b → G.Space),
    Measurable r ∧ (∀ x, Chapter1.joint K U p (r x)) ∧ ∀ x y m,
      (IntervalCode L (b m)).rel (x m) (y m) ↔
        Interval.Prefix (G.diagram m) (G.height m) (r x m) (r y m)

/-- Each coordinate on each whole class has its upper degree. One
class carries a copy at every coordinate bound at once. -/
def AttainsBounds (K : N → Chapter1.Relation G.Space) : Prop :=
  ∀ U : Set N,
    (∀ p m, Chapter1.Reduces
      (fun x y : Chapter1.pointClass (Chapter1.joint K U) p =>
        Interval.Prefix (G.diagram m) (G.height m) (x.val m) (y.val m))
      (IntervalCode L (forestBound G.height L F S T H m U)).rel) ∧
    G.HasCoordinateCopy L K U (fun m => forestBound G.height L F S T H m U)

/-- The full conclusion of the corollary, with the finite part including
the scalar system, its minimum and the single simultaneous Borel family. -/
def ConditionalBounds : Prop :=
  (∀ (U : Set N) (b : G.Cut), b ≤ G.height →
    ((∀ K, G.PermittedKernels F S T H K → G.HasCoordinateCopy L K U b) ↔
      ∀ m, b m ≤ forestBound G.height L F S T H m U)) ∧
  (Finite M →
    (∀ j, forestAdmissible G.height L F S T H j ↔
      ∀ m, forestScalarAdmissible G.height L F S T H m (j m)) ∧
    (∀ m U, forestBound G.height L F S T H m U =
      Chapter1.minResidual (forestScalarAdmissible G.height L F S T H m) (G.height m) U) ∧
    ((∀ m, (Chapter1.noMaxTargets T
      (BankSharpness.allowedLengths L (G.height m) H)).Countable) →
      ∃ K, G.PermittedKernels F S T H K ∧
        (∀ i, MeasurableSet {p : G.Space × G.Space | K i p.1 p.2}) ∧ G.AttainsBounds L F S T H K))

/-- The portion of Theorem 4.6.1 used for the forward implication. -/
def CommonMap (K : N → Chapter1.Relation G.Space) : Prop :=
  ∃ (j : ∀ i, G.SupportedCut (F i)) (g : G.Space → G.Space),
    Measurable g ∧
    (∀ i x y, K i (g x) (g y) ↔ G.Prefix (j i).val x y) ∧
    ∀ x y m, Interval.Prefix (G.diagram m) (G.height m) (g x m) (g y m) ↔
        Interval.Prefix (G.diagram m) (G.height m) (x m) (y m)

theorem bounds_from_common_map [Countable M] [Nonempty M] [∀ r, Nonempty (Y r)]
    (ht : G.AddressTails) (hw : ∀ m, PrintedWidthTwo (L:=G.ladder m) (G.height m))
    (hH : ∀ r y, H r y y)
    (hmap : ∀ K, G.PermittedKernels F S T H K → G.CommonMap F K) :
    G.ConditionalBounds L F S T H := by
  let P := G.coordinateData ht hw
  constructor
  · intro U b hb
    constructor
    · exact ForestBounds.forced_le_bound P L F S T H G.count hH U b hb
    · intro h K hK
      obtain ⟨j, g, mg, hk, he⟩ := hmap K hK
      let v (m : M) (i : N) := (j i).val m
      have hv : forestAdmissible G.height L F S T H v :=
        ForestBounds.rules_on_copy P L F S T H G.count hK.2.2
          (fun m i => (j i).property.1 m) (fun m i => (j i).property.2 m) mg hk
      exact ForestBounds.copy_on_common_map P L F S T H G.count (K := K) hv mg hk he U b h
  · intro hfin
    exact ⟨forestAdmissible_iff_scalar G.height L F S T H G.count,
      forestBound_eq_scalar G.height L F S T H G.count hH,
      ForestBounds.simultaneous_borel P L F S T H G.count hH⟩

end
end InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec
