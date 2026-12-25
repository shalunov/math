import IUGregoryActualGammaFormulaPlacement
import IUGregoryOriginalPhysicalLabels
import IUGregoryActualUnarySubformulaRecordsStock

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

/-- The actual numeric occurrence chart uses only the original
language. A missing raw conjunct goes to the existing logical
support row, never to an invented new symbol. -/
theorem ActualGammaFormulaPlacement.marked_symbols
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank}
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {base d x : ℕ} {p : Formula (base+d)}
    (place : ActualGammaFormulaPlacement (E:=E) nums base d p x) :
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (base+d) (x+4) := by
  induction place with
  | @equality d x i j atom =>
    have head := (parser.2 (base+d) x).1 _ _ _ atom
    apply RawBank.UsesOnlySymbols.of_local
    · intro k l args ha
      rw [head] at ha
      have eq := Instruction.relation.inj ha
      exact Or.inr ⟨eq.2.1.symm,eq.1.symm⟩
    · intro m j hj
      simp [RawBank.Depends,head] at hj
  | @relation d x k l args atom =>
    have head := (parser.2 (base+d) x).1 _ _ _ atom
    apply RawBank.UsesOnlySymbols.of_local
    · intro r sym es ha
      rw [head] at ha
      exact Or.inl ⟨l,(Instruction.relation.inj ha).2.1⟩
    · intro m j hj
      simp [RawBank.Depends,head] at hj
  | @negation d x y p hPair _ ih =>
    have head := (parser.2 (base+d) x).2.1 _ hPair
    apply RawBank.UsesOnlySymbols.of_local
    · intro m l e he
      rw [head] at he
      cases he
    · intro m j hj
      rw [RawBank.Depends,head] at hj
      cases hj
      exact ih
  | @existential d x y p hPair _ ih =>
    have head := (parser.2 (base+d) x).2.2.1 _ hPair
    apply RawBank.UsesOnlySymbols.of_local
    · intro m l e he
      rw [head] at he
      cases he
    · intro m j hj
      rw [RawBank.Depends,head] at hj
      cases hj
      exact ih
  | @conjunction d x c ps chart hPair members _ ih =>
    obtain ⟨head,hChildren⟩ := (parser.2 (base+d) x).2.2.2.1 _ hPair
    apply RawBank.UsesOnlySymbols.of_local
    · intro m l e he
      rw [head] at he
      cases he
    · intro m j hj
      rw [RawBank.Depends,head] at hj
      obtain ⟨k,hk⟩ := hj
      rw [hChildren k] at hk
      by_cases live : rawMem E k c
      · rw [ite_eq_left live] at hk
        cases hk
        obtain ⟨i,hi⟩ := (members k).mp live
        simpa only [hi] using ih i
      · rw [ite_eq_right live] at hk
        cases hk
        exact RawBank.support_usesOnlySymbols parser.1 (by decide)

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.ActualGammaFormulaPlacement.marked_symbols
