import IU924

open IU924 IU924Types MeasureTheory Function InvariantsUniversality.PrimeExtension

#check IU922.simultaneous_with_witnesses
#print IU924.fixedT
#print IU924.Witnessed
#print IU924.printed_degree_of_example_9_2_4
#print IU924.OriginalResult
#print IU924.sameEmbedding
#print IU924.reductions
#print IU924.comparison
#print IU924.physical
#print IU924.allCoarsenings
#print IU924.rowPull
#print IU924.rowDelta
#print IU924.choices
#print IU924.qualifying
#print IU924Types.Uniform
#print Brief922.good
#print Brief922.eff
#print Brief922.delta
#print IU922.N
#print IU922.proj
#print IU922.E
#print IU922.F
#print axioms IU922.simultaneous_with_witnesses
#print axioms IU924Types.of_presentation
#print axioms IU924.printed_degree_of_example_9_2_4

namespace Printed924

local notation "A" => IU922.N fixedT

example : fixedT = IU922.simultaneous_with_witnesses.choose_spec.choose_spec.choose := rfl

example : Brief922.rc A ∧ IsClosed A ∧ IU922.proj '' A = IU922.C fixedJ fixedL ∧
    Brief922.delta ((IU922.E A).r) ∧ Measurable (fun x : A => IU922.proj x) ∧
    ∃ e : Rows → A, Continuous e ∧ Injective e ∧ Measurable e ∧
    (∀ x y, {p : ℕ × ℕ | ∃ k,
      IU922.proj (e x) p.1 (Nat.pair p.2 k) ≠ IU922.proj (e y) p.1 (Nat.pair p.2 k)} =
      {p : ℕ × ℕ | ∃ k, x p.1 (Nat.pair p.2 k) ≠ y p.1 (Nat.pair p.2 k)}) ∧
    ((∀ x y : A, ((IU922.E A).r) x y ↔ IU922.F (IU922.proj x) (IU922.proj y)) ∧
      (∀ x y, IU922.F x y ↔ ((IU922.E A).r) (e x) (e y))) ∧
    ∀ I J : BitIdeal ℕ,
      (∀ x y : A, rowPull A (comparison I J) x y ↔
        (primeCompose I J).Rel (flatten (IU922.proj x)) (flatten (IU922.proj y))) ∧
      (∀ x y, (primeCompose I J).Rel (flatten x) (flatten y) ↔
        rowPull A (comparison I J) (e x) (e y)) := by
  obtain ⟨w,c,h⟩ := printed_degree_of_example_9_2_4
  obtain ⟨_,_,_,_,_,_,_,_,_,p,r,_⟩ := w
  exact ⟨r,c,p,h.effective,h.projection,h.reverse⟩

example : ∀ T : Rows → Rows → Prop, Equivalence T →
    MeasurableSet {p : Rows × Rows | T p.1 p.2} →
    (∀ x y, IU922.F x y → T x y) →
    let G (x y : B) := x = y ∨ x ∈ A ∧ y ∈ A ∧ T (IU922.proj x) (IU922.proj y)
    Equivalence G ∧ MeasurableSet {p : B × B | G p.1 p.2} ∧
    (∀ x ∈ A, ∀ y ∈ A, G x y ↔ T (IU922.proj x) (IU922.proj y)) ∧
    (∀ x ∉ A, ∀ y, G x y ↔ x = y) ∧
    (Brief922.delta (fun x y => T (rowPresentation (bits x)) (rowPresentation (bits y))) →
      Brief922.delta G) ∧
    ∀ P : B → B → Prop, Brief922.delta P → (∀ x y, G x y → P x = P y) →
    (Brief922.good P ∨ ∃ μ : ℕ → Law, Uniform μ ∧ ∀ x,
      (∃ n, 0 < (μ n : Measure B) {y | P x y}) ∨ ¬IsMeagre {y | P x y} ∨
      ({y | P x y} : Set B).Nonempty ∧ IsSigmaCompact {y | P x y}) →
    ∃ s : B → B, Brief922.delta (fun x y => s x = y) ∧ Measurable s ∧
      (∀ x, P x (s x)) ∧ (∀ x y, G x y → s x = s y) ∧ ∃ a : B, ∀ x ∈ A, s x = a :=
  printed_degree_of_example_9_2_4.2.2.coarser

example : choices A ((IU922.E A).r) := printed_degree_of_example_9_2_4.2.2.selects

end Printed924
