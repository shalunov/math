import IUForestScope463
import IUPrintedForestCanonization461Stock

/-! Invariants and Universality, Corollary 4.6.3 (tf:forestbounds).
Fix the singleton parameter and the extra real in Theorem 4.6.1. -/

universe u v w z s
namespace InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec
open Set MeasureTheory Ordinal Order
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section

variable {M : Type v} {N : Type w} {R : Type z} {Y : R → Type s}
  [Countable M] [Nonempty M] [Countable N]
  [∀ r, MeasurableSpace (Y r)]
  (G : PrintedForestDiagramSpec.{u,v} M) (L : LadderSystem.{u})
  (F : N → Finset M) (S T : R → Set N) (H : ∀ r, Chapter1.Relation (Y r))

theorem common_map_of_461 (ht : G.AddressTails) {K : N → Chapter1.Relation G.Space}
    (hK : G.PermittedKernels F S T H K) : G.CommonMap F K := by
  let _ := G.space_polish
  let _ : Nonempty G.Space := ⟨fun m => diagramDefault (G.diagram m)⟩
  let A (i : N) (_ : Unit) := K i
  have ha (i : N) : AnalyticSet {p : Unit × G.Space × G.Space | A i p.1 p.2.1 p.2.2} :=
    (hK.1.analytic i).preimage continuous_snd
  obtain ⟨W, _, nW, B, _, dB, j, h, _, mh, _, _, _, hp, hk, _⟩ :=
    G.printed_forest_canonization_4_6_1 ht F A (fun i _ => hK.1.equivalence i)
      (fun i _ => hK.1.coarser i) (fun i _ => hK.2.1 i) ha univ
      isOpen_univ.baireMeasurableSet (not_isMeagre_of_isOpen isOpen_univ univ_nonempty)
  let _ : Nonempty W := nW.to_subtype
  obtain ⟨z, hz⟩ := dB.nonempty
  let p : B := ⟨z, hz⟩
  let t : PrintedCantor := fun _ => false
  let e (x : G.Space) : G.ForestInput B := (p, x, t)
  have me : Measurable e := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  exact ⟨fun i => j i p, fun x => (h (e x)).val, (mh.comp me).subtype_val,
    fun i x y => hk p x y t t i, fun x y m => hp (e x) (e y) m _ le_rfl⟩

variable [∀ r, StandardBorelSpace (Y r)] [∀ r, Nonempty (Y r)]

/-- The original diagrams, arbitrary prescribed finite supports, and
arbitrary families of analytic targets as in (1.1). -/
theorem printed_conditional_bounds_4_6_3 [Nonempty N] (ht : G.AddressTails)
    (hH : ∀ r, Equivalence (H r) ∧ AnalyticBorelGraph (H r)) :
    G.ConditionalBounds L F S T H :=
  G.bounds_from_common_map L F S T H ht
    (fun m => printedWidthTwo_of_finiteTailSchedule (ht m)) (fun r => (hH r).1.refl)
    (fun _ h => G.common_map_of_461 F S T H ht h)

/-- A printed forest from just the positive countable heights. -/
def forestAt (a : M → Ordinal.{u}) (hc : ∀ m, Countable (Iio (a m))) (ha : ∀ m, 0 < a m) :
    PrintedForestDiagramSpec.{u,v} M :=
  let P m := instantiatedPrintedIntervalTheorem (a m) (hc m)
  ⟨a, fun m => (P m).L, fun m => (P m).schedule, hc, ha⟩

/-- The same full conclusion for every nonempty countable index set and
every vector of positive countable heights, without schedule parameters. -/
theorem printed_conditional_bounds_4_6_3_at_heights [Nonempty N]
    (a : M → Ordinal.{u}) (hc : ∀ m, Countable (Iio (a m))) (ha : ∀ m, 0 < a m)
    (hH : ∀ r, Equivalence (H r) ∧ AnalyticBorelGraph (H r)) :
    (forestAt a hc ha).ConditionalBounds L F S T H :=
  (forestAt a hc ha).printed_conditional_bounds_4_6_3 L F S T H
    (fun m => (instantiatedPrintedIntervalTheorem (a m) (hc m)).finiteTails) hH

end
#print axioms printed_conditional_bounds_4_6_3
#print axioms printed_conditional_bounds_4_6_3_at_heights
end InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec
