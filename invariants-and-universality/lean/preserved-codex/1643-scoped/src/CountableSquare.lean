import AnswerDefs

namespace InvariantsUniversality.FixedMoving
open Cardinal InvariantsUniversality.MissingColors
universe u

/-- At the countable cardinal, a single label suffices on both axes.
The label of point n stores its row and column through index n.
Read the entry from the label with the larger index. -/
theorem countable_common_label (K : Type u) [Countable K] [Infinite K] :
    ∃ F : K → K → K, ∀ A : K → K → K, ∃ h : K → K,
      ∀ x y, F (h x) (h y) = A x y := by
  let Code := Σ n : ℕ, Fin (n + 1) → K × K
  let index : K ≃ ℕ := Classical.choice nonempty_equiv_of_countable
  let pack : Code ≃ K := Classical.choice nonempty_equiv_of_countable
  let read (p q : Code) : K :=
    if h : q.1 ≤ p.1 then (p.2 ⟨q.1, Nat.lt_succ_of_le h⟩).1
    else (q.2 ⟨p.1, Nat.lt_succ_of_lt (lt_of_not_ge h)⟩).2
  refine ⟨fun x y => read (pack.symm x) (pack.symm y), fun A => ?_⟩
  let code (x : K) : Code :=
    ⟨index x, fun i => (A x (index.symm i.val), A (index.symm i.val) x)⟩
  refine ⟨fun x => pack (code x), fun x y => ?_⟩
  simp [read, code]

theorem countable_sierpinski : Sierpinski (Label (ℵ₀ : Cardinal.{u})) := by
  let K := Label (ℵ₀ : Cardinal.{u})
  let _ : Countable K := mk_le_aleph0_iff.mp (label_card _).le
  let _ : Infinite K := aleph0_le_mk_iff.mp (label_card _).ge
  obtain ⟨F, hF⟩ := countable_common_label K
  refine ⟨F, fun A => ?_⟩
  obtain ⟨h, hh⟩ := hF A
  exact ⟨h, h, hh⟩

end InvariantsUniversality.FixedMoving

#print axioms InvariantsUniversality.FixedMoving.countable_common_label
#print axioms InvariantsUniversality.FixedMoving.countable_sierpinski
