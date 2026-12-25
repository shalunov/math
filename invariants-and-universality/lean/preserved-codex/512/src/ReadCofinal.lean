import IUWholePrefixClassUpper

/-! Independent-Classes.tex, ind:test, lines 120–123 and 130–133. -/

open InvariantsUniversality.Chapter4.Interval

namespace IU.Ch5

/-- Read the fixed ladder at a countable limit from the given cofinal
sequence. For each source coordinate choose a sufficient target coordinate
at least as late in the sequence. Product absorption allows different
source coordinates to use the same target coordinate. -/
theorem read_cofinal (K : LadderSystem.{0}) {a : Ordinal.{0}}
    (ha : Order.IsSuccLimit a) (hc : Countable (Set.Iio a)) (b : ℕ → Ordinal.{0})
    (lo : ∀ i, b i < a) (inc : StrictMono b) (cof : ∀ x < a, ∃ i, x ≤ b i) :
    Reduces (FS K a) (Product fun i => FS K (b i)) := by
  rw [fs_limit K ha]
  let B (i : ℕ) := FS K (b i)
  have read (n : ℕ) : Reduces (FS K (K.stages a ha n).val) (Product B) := by
    obtain ⟨i,hi⟩ := cof _ (K.stages a ha n).property
    have h : (K.stages a ha n).val ≤ b (max n i) :=
      hi.trans (inc.monotone (le_max_right n i))
    exact (fsMono K _ (countableOrdinalDown hc (lo (max n i)).le) _ h).trans
      (factor_reduces_product B (max n i))
  exact (product_reduces _ (fun _ => Product B) read).trans
    (productAbsorbs B (fun i => fsAbsorbs K (b i)))

end IU.Ch5

#print axioms IU.Ch5.read_cofinal
