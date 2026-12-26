import IU251IdealPrime

open InvariantsUniversality.LeastSupports.IdealField (printed_254_oneColumn)

namespace LS.IdealPrime.Transport251

/-- Least-Supports, Corollary 2.5.2 (ls:cmr45-6).
The target graph need only be analytic. -/
theorem printed_252 {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : Setoid Y} (I : Idealistic F) :
    ¬ ∃ f : X OneColumn → Y, Measurable f ∧ ∀ x z, P x z ↔ F.r (f x) (f z) := by
  rintro ⟨f, hf, hred⟩
  obtain ⟨g, hg, y, hy⟩ := (printed_251 I).1 f hf (fun x z => (hred x z).mp)
  -- Supply the original receiver with the one-column field used in §2.5.1.
  have one : CellTheorem LS.OneColumn := by
    intro Z _ _ _ _ K hi hp hc hb R hr hs
    exact printed_254_oneColumn K (sigma254 hi) hp (ccc254 hi hc) hb R hr hs
  -- On the full copy f ∘ g is pointwise F-equivalent to the constant y.
  -- Thus the constant map itself would be a Borel reduction.
  refine cmr45_6 (oneField one) I ⟨fun _ => y, measurable_const, ?_⟩
  intro x z
  refine ((hg.2.2 x z).symm.trans (hred (g x) (g z))).trans ?_
  exact ⟨fun h => F.iseqv.trans (F.iseqv.symm (hy x)) (F.iseqv.trans h (hy z)),
    fun h => F.iseqv.trans (hy x) (F.iseqv.trans h (F.iseqv.symm (hy z)))⟩

end LS.IdealPrime.Transport251
