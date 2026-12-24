import IUPrintedDegreeCNFExactStock
import IUPrintedPairDegreeStandardPalettesStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Set Function
open Chapter4.FiberTests DegreeOrdinal
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000

def PrintedStandardPaletteDegreeBound {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a) (d : ℕ) : Prop :=
  ∀ (C : Type (u+1)) [MeasurableSpace C] [StandardBorelSpace C]
    (c : PrintedInequivalentPair (printedDiagramSpec N.schedule)→C),
      PrintedPairColoringValid N c→PrintedPairRestrictionFor N (ActualPrefix M b) d c

private theorem printedCanonical_standard_color {a : Ordinal.{u}}
    (N : InstantiatedPrintedIntervalTheorem a) (ca : Countable (Rank a)) :
    PrintedPairColoringValid N (printedPairSymbol N.schedule) :=
  ⟨printedPairSymbol_measurable N.schedule ca,
    printedPairSymbol_invariance N.schedule ca,printedPairSymbol_symm N.schedule ca⟩

theorem printed_standard_palette_4_5_4_finite {m n d : ℕ} (hm : 0<m) (hmn : m≤n)
    (M : InstantiatedPrintedIntervalTheorem (m : Ordinal.{u}))
    (N : InstantiatedPrintedIntervalTheorem (n : Ordinal.{u})) :
    PrintedStandardPaletteDegreeBound M N d ↔ 2*m+(2*m-n-1)≤d := by
  constructor
  · intro h
    apply (printed_pair_degree_4_5_4_finite hm hmn M N).mp
    intro C _ _ _ c hc
    have _ : Countable C := inferInstance
    let _ : StandardBorelSpace C := inferInstance
    exact h C c hc
  · intro hd C _ _ c hc
    obtain ⟨B,mB,hg,t,ht,hF⟩ := printed_pair_degree_4_5_4_finite_joint hm hmn M N
      (J:=Unit) (Y:=fun _=>C) (fun _=>c) (fun _=>hc)
    exact ⟨B,mB,hg,t.image (fun f=>f ()),Finset.card_image_le.trans (ht.trans hd),
      fun p hx hy=>Finset.mem_image.mpr ⟨_,hF p hx hy,rfl⟩⟩

theorem printed_standard_palette_4_5_4_infinite_finite {a : Ordinal.{u}} {m d : ℕ}
    (hm : 0<m) (ha : ω≤a)
    (M : InstantiatedPrintedIntervalTheorem (m : Ordinal.{u}))
    (N : InstantiatedPrintedIntervalTheorem a) (ca : Countable (Rank a)) :
    PrintedStandardPaletteDegreeBound M N d ↔ 2*m≤d := by
  constructor
  · intro h
    let _ : Countable (Rank a) := ca
    have cm : Countable (Rank (m : Ordinal.{u})) := (printedFiniteRankOrderIso m).symm.injective.countable
    have hmO : (0 : Ordinal.{u})<(m : Ordinal.{u}) := by exact_mod_cast hm
    have lo := (printedCanonicalPalette_finite_bound M N cm ca hmO d
      (h _ _ (printedCanonical_standard_color N ca))).2
    rw [Nat.card_congr (printedFiniteRankOrderIso m).symm.toEquiv,Nat.card_fin] at lo
    exact lo
  · intro hd C _ _ c hc
    obtain ⟨B,mB,hg,t,ht,hF⟩ := printed_pair_degree_4_5_4_infinite_finite_joint hm ha M N ca
      (J:=Unit) (Y:=fun _=>C) (fun _=>c) (fun _=>hc)
    exact ⟨B,mB,hg,t.image (fun f=>f ()),Finset.card_image_le.trans (ht.trans hd),
      fun p hx hy=>Finset.mem_image.mpr ⟨_,hF p hx hy,rfl⟩⟩

theorem printed_standard_palette_4_5_4_no_finite {a b : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem b) (N : InstantiatedPrintedIntervalTheorem a)
    (cb : Countable (Rank b)) (ca : Countable (Rank a)) (hb : ω≤b) (d : ℕ) :
    ¬PrintedStandardPaletteDegreeBound M N d := by
  intro H
  let _ : Countable (Rank a) := ca
  exact printedCanonicalPalette_infinite_lower M N cb ca hb d (H _ _ (printedCanonical_standard_color N ca))

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_standard_palette_4_5_4_finite
#print axioms InvariantsUniversality.Chapter4.Interval.printed_standard_palette_4_5_4_infinite_finite
#print axioms InvariantsUniversality.Chapter4.Interval.printed_standard_palette_4_5_4_no_finite
