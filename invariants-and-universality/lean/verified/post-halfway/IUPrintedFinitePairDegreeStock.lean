import IUPrintedJointPairPaletteStock
import IUPrintedFiniteForcedAlphabetCountStock

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal
open Chapter4.FiberTests
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

/-- At positive finite heights the printed bound holds even for the
joint values of a countable family of arbitrary standard Borel colors. -/
theorem printed_pair_degree_4_5_4_finite_joint {m n : ℕ} (hm : 0<m) (hmn : m≤n)
    (M : InstantiatedPrintedIntervalTheorem (m : Ordinal.{u}))
    (N : InstantiatedPrintedIntervalTheorem (n : Ordinal.{u}))
    {J : Type v} [Countable J] {Y : J→Type w}
    [∀ j,MeasurableSpace (Y j)] [∀ j,StandardBorelSpace (Y j)]
    (c : ∀ j,PrintedInequivalentPair (printedDiagramSpec N.schedule)→Y j)
    (hC : ∀ j,PrintedPairColoringValid N (c j)) :
    PrintedPairRestrictionFor N (ActualPrefix M (m : Ordinal.{u})) (2*m+(2*m-n-1)) (fun p j=>c j p) := by
  let _ : Countable (Rank (m : Ordinal.{u})) := (printedFiniteRankOrderIso m).symm.injective.countable
  let _ : Countable (Rank (n : Ordinal.{u})) := (printedFiniteRankOrderIso n).symm.injective.countable
  let _ : Finite (Rank (n : Ordinal.{u})) := Finite.of_injective (printedFiniteRankOrderIso n).symm
    (printedFiniteRankOrderIso n).symm.injective
  let _ : Finite (PrintedPairSymbols (n : Ordinal.{u})) := Finite.of_injective
    (fun p=> (⟨printedFinitePairDigit n p,printedFinitePairDigit_lt n p⟩ : Fin (3*n-1)))
    (fun _ _ hp=>printedFinitePairDigit_injective n (congrArg Fin.val hp))
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel inferInstance M
  have hmO : (0 : Ordinal.{u})<(m : Ordinal.{u}) := by exact_mod_cast hm
  have hmnO : (m : Ordinal.{u})≤(n : Ordinal.{u}) := by exact_mod_cast hmn
  obtain ⟨T,e,hcard⟩ := printedFinite_forcedAlphabet_count_attained.{u} m n hmn
  obtain ⟨f,mf,red,hr⟩ := printed_forced_types_4_5_3_finite_exact M N hmO hmnO
    (Ordinal.natCast_lt_omega0 n) T e
  obtain ⟨B,q,mB,hg,hcolors⟩ := printedJointPairColors_from_reduction N (ActualPrefix M (m : Ordinal.{u}))
    inferInstance (hmO.trans_le hmnO) c hC f mf red
  let A := q '' PrintedForcedAlphabet T
  have fA : A.Finite := (Set.toFinite _ : (PrintedForcedAlphabet T).Finite).image q
  refine ⟨B,mB,hg,fA.toFinset,?_,?_⟩
  · rw [←Set.ncard_eq_toFinset_card _ fA,←hcard]
    exact Set.ncard_image_le (Set.toFinite _)
  · intro p hp₀ hp₁
    have h := hcolors p hp₀ hp₁
    rw [hr] at h
    exact fA.mem_toFinset.mpr h

/-- The exact lower witness is the actual canonical type map. It is a
finite invariant Borel coloring, and any actual Borel restriction carrying
the smaller jump uses at least the printed number of colors. -/
theorem printed_pair_degree_4_5_4_finite_lower {m n d : ℕ} (hm : 0<m)
    (M : InstantiatedPrintedIntervalTheorem (m : Ordinal.{u}))
    (N : InstantiatedPrintedIntervalTheorem (n : Ordinal.{u}))
    (h : PrintedPairRestrictionFor N (ActualPrefix M (m : Ordinal.{u})) d (printedPairSymbol N.schedule)) :
    2*m+(2*m-n-1)≤d := by
  let _ : Countable (Rank (m : Ordinal.{u})) := (printedFiniteRankOrderIso m).symm.injective.countable
  let _ : Countable (Rank (n : Ordinal.{u})) := (printedFiniteRankOrderIso n).symm.injective.countable
  have hmO : (0 : Ordinal.{u})<(m : Ordinal.{u}) := by exact_mod_cast hm
  obtain ⟨_,_,⟨f,mf,hf,red⟩,v,hv,hC⟩ := h
  obtain ⟨T,e,sub⟩ := printed_forced_types_4_5_3_lower M N inferInstance inferInstance hmO f mf red
  have hV : PrintedForcedAlphabet T⊆(↑v : Set (PrintedPairSymbols (n : Ordinal.{u}))) := by
    intro p hp
    obtain ⟨j,rfl⟩ := sub hp
    exact hC _ (hf (mem_range_self j.1.1)) (hf (mem_range_self j.1.2))
  exact (printedFinite_forcedAlphabet_count_lower m n T e).trans
    ((Set.ncard_le_ncard hV (Finset.finite_toSet v)).trans (by simpa only [Set.ncard_coe_finset] using hv))

/-- Exact first-number formula of 4.5.4 when the outer height is finite. -/
theorem printed_pair_degree_4_5_4_finite {m n d : ℕ} (hm : 0<m) (hmn : m≤n)
    (M : InstantiatedPrintedIntervalTheorem (m : Ordinal.{u}))
    (N : InstantiatedPrintedIntervalTheorem (n : Ordinal.{u})) :
    (∀ (C : Type (u+1)) [Finite C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
        (c : PrintedInequivalentPair (printedDiagramSpec N.schedule)→C),
      PrintedPairColoringValid N c → PrintedPairRestrictionFor N (ActualPrefix M (m : Ordinal.{u})) d c) ↔
      2*m+(2*m-n-1)≤d := by
  constructor
  · intro h
    let hc : Countable (Rank (n : Ordinal.{u})) := (printedFiniteRankOrderIso n).symm.injective.countable
    let _ : Finite (PrintedPairSymbols (n : Ordinal.{u})) := Finite.of_injective
      (fun p=> (⟨printedFinitePairDigit n p,printedFinitePairDigit_lt n p⟩ : Fin (3*n-1)))
      (fun _ _ hp=>printedFinitePairDigit_injective n (congrArg Fin.val hp))
    let c := printedPairSymbol N.schedule
    exact printed_pair_degree_4_5_4_finite_lower hm M N (h _ c
      ⟨printedPairSymbol_measurable N.schedule hc,
        printedPairSymbol_invariance N.schedule hc,printedPairSymbol_symm N.schedule hc⟩)
  · intro hd C hFinite _ _ c hc
    let _ : Countable C := inferInstance
    let _ : StandardBorelSpace C := inferInstance
    obtain ⟨B,mB,hg,t,ht,hColors⟩ := printed_pair_degree_4_5_4_finite_joint hm hmn M N
      (J:=Unit) (Y:=fun _=>C) (fun _=>c) (fun _=>hc)
    refine ⟨B,mB,hg,t.image (fun v=>v ()),?_,?_⟩
    · exact Finset.card_image_le.trans (ht.trans hd)
    · intro p hx hy
      exact Finset.mem_image.mpr ⟨_,hColors p hx hy,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_pair_degree_4_5_4_finite
#print axioms InvariantsUniversality.Chapter4.Interval.printed_pair_degree_4_5_4_finite_joint
