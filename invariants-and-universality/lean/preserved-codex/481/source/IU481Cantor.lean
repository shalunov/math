import IU481PotentialInterface
import IUPrimeExtensionUniversalRanks

namespace InvariantsUniversality.Chapter4.HighSources

open Set Filter Ordinal Order InvariantsUniversality.PrimeExtension

theorem countable_iff_lt_omega_one (a : Ordinal.{0}) :
    Countable (Iio a) ↔ a < ω₁ := by
  rw [Ordinal.ToType.mk.toEquiv.countable_iff, ← Cardinal.mk_le_aleph0_iff,
    Cardinal.mk_toType, Cardinal.card_le_iff, Cardinal.succ_aleph0, Cardinal.ord_aleph]

/-- Clopen tests closed under pointwise eventual limits. The stabilization
time can depend on the input. -/
inductive Iter : Set Cantor → Prop
  | cell {s : Set Cantor} : IsClopen s → Iter s
  | lim {s : Set Cantor} (t : ℕ → Set Cantor) (ht : ∀ n, Iter (t n))
      (he : ∀ x, ∀ᶠ n in atTop, x ∈ t n ↔ x ∈ s) : Iter s

namespace Iter

theorem compl {s : Set Cantor} (h : Iter s) : Iter sᶜ := by
  induction h with
  | cell hc => exact cell hc.compl
  | lim t _ he ih =>
    refine lim (fun n => (t n)ᶜ) ih fun x => ?_
    exact (he x).mono fun _ e => not_congr e

theorem union_cell {s u : Set Cantor} (hs : IsClopen s) (h : Iter u) : Iter (s ∪ u) := by
  induction h with
  | cell hc => exact cell (hs.union hc)
  | lim t _ he ih =>
    refine lim (fun n => s ∪ t n) ih fun x => ?_
    exact (he x).mono fun _ e => or_congr Iff.rfl e

theorem union {s u : Set Cantor} (hs : Iter s) (hu : Iter u) : Iter (s ∪ u) := by
  induction hs with
  | cell hc => exact union_cell hc hu
  | lim t _ he ih =>
    refine lim (fun n => t n ∪ u) ih fun x => ?_
    exact (he x).mono fun _ e => or_congr e Iff.rfl

theorem iUnion (s : ℕ → Set Cantor) (hs : ∀ n, Iter (s n)) : Iter (⋃ n, s n) := by
  let t (n : ℕ) : Set Cantor := {x | ∃ i ≤ n, x ∈ s i}
  have ht (n) : Iter (t n) := by
    induction n with
    | zero =>
      have e : t 0 = s 0 := by ext x; simp [t]
      rw [e]
      exact hs 0
    | succ n ih =>
      have e : t (n+1) = t n ∪ s (n+1) := by
        ext x
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases Nat.eq_or_lt_of_le hi with rfl | hlt
          · exact Or.inr hx
          · exact Or.inl ⟨i, Nat.le_of_lt_succ hlt, hx⟩
        · rintro (⟨i, hi, hx⟩ | hx)
          · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
          · exact ⟨n+1, le_rfl, hx⟩
      rw [e]
      exact ih.union (hs (n+1))
  refine lim t ht fun x => ?_
  by_cases hx : x ∈ ⋃ n, s n
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (eventually_ge_atTop i).mono fun n hn => ⟨fun _ => hx, fun _ => ⟨i, hn, hi⟩⟩
  · exact Eventually.of_forall fun _ =>
      ⟨fun ⟨i, _, hi⟩ => mem_iUnion.mpr ⟨i, hi⟩, fun h => (hx h).elim⟩

theorem of_measurable {s : Set Cantor} (hs : MeasurableSet s) : Iter s := by
  classical
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen s ho =>
    let : Nonempty CubeCellName := ⟨⟨0, Fin.elim0⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat CubeCellName
    rw [open_covered_by_countable_cubeCells s ho he]
    apply iUnion
    intro n
    split
    · exact cell ⟨cubeCell_closed _, cubeCell_open _⟩
    · exact cell isClopen_empty
  | compl _ _ ih => exact ih.compl
  | iUnion t _ _ ih => exact iUnion t ih

end Iter

theorem hardTest (ξ : Ordinal.{0}) (hξ : 1 ≤ ξ) (hc : Countable (Iio ξ)) :
    ∃ s : Set Cantor, Iter s ∧ ¬ PrimePi ξ s := by
  obtain ⟨s, hs, h⟩ := cantor_borel_strict_pi_rank ξ hξ
    ((countable_iff_lt_omega_one ξ).mp hc)
  exact ⟨s, Iter.of_measurable hs, h⟩

end InvariantsUniversality.Chapter4.HighSources
