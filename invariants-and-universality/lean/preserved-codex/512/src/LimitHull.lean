import LimitOne
import Hull

/-! Corollary 5.1.2, `ind:test`, Independent-Classes.tex lines 120–123
and 130–133. Build a single countable reference model for all the
chosen types before repeating the corresponding model in each class. -/

namespace IU.Ch5

/-- One representative in the ambient model for each selected type
suffices. The infinite seed also handles an empty family of types. -/
theorem limit_hull {M I : Type} [Infinite M] [Countable I] (S : Theory M I)
    (rich : Rich S) (realized : ∀ i, ∃ c, S.tag c = some i) :
    ∃ G : (∀ i, Component S i) → Models S ℕ, Measurable G ∧
      ∀ x y, (∀ i, LocIso (x i) (y i)) ↔ Isomorphic (G x) (G y) := by
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice realized
  let seed := Infinite.natEmbedding M
  obtain ⟨B, hc, hs, he⟩ := countable_hull S.D (fun _ => S.count _) S.pull
    (Set.range seed ∪ Set.range r) ((Set.countable_range _).union (Set.countable_range _))
  obtain ⟨A, hA⟩ := enumerate S B hc he
  have infinite : A.B.Infinite := by
    rw [hA]
    exact (Set.infinite_range_of_injective seed.injective).mono
      (Set.Subset.trans Set.subset_union_left hs)
  have covers : Function.Surjective A.lab := by
    intro i
    have hb : r i ∈ A.B := hA.symm ▸ hs (Or.inr (Set.mem_range_self i))
    obtain ⟨j, hj⟩ := A.cover _ hb (by simp [hr])
    exact ⟨j, Option.some.inj <|
      (A.mark j).symm.trans ((S.invariant hj).symm.trans (hr i))⟩
  obtain ⟨F, hF, _, hmatch⟩ := A.replace rich
  obtain ⟨u⟩ := A.enumeration infinite
  obtain ⟨G, hG, hIso⟩ := renumber S u
  let copies : (∀ i, Component S i) → A.Input := fun x j => x (A.lab j)
  have hcopies : Measurable copies :=
    Measurable.of_eval fun j => measurable_pi_apply (A.lab j)
  refine ⟨G ∘ F ∘ copies, hG.comp (hF.comp hcopies), fun x y => ?_⟩
  change _ ↔ Isomorphic (G (F (copies x))) (G (F (copies y)))
  rw [hIso, hmatch]
  constructor
  · intro h
    exact ⟨Equiv.refl _, fun _ => rfl, fun j => h (A.lab j)⟩
  · rintro ⟨d, hd, h⟩ i
    obtain ⟨j, rfl⟩ := covers i
    have hj : LocIso (x (A.lab j)) (y (A.lab (d j))) := h j
    rw [← hd j] at hj
    exact hj

end IU.Ch5

#print axioms IU.Ch5.limit_hull
