import Reference
import Hull
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Data.Quot

/-! Independent-Classes.tex, ind:thm:class, lines 104–108. -/

namespace IU.Ch5

/-- For every marked type, enumerate all its classes in the hull. The initial
witnesses guarantee infinitely many different classes, but need not cover it. -/
private theorem enumerate_classes {M I : Type} (T : Theory M I) (B : Set M)
    (hc : B.Countable) (i : I) (w : ℕ → M) (hw : ∀ n, w n ∈ B)
    (ht : ∀ n, T.tag (w n) = some i)
    (hi : ∀ n m, T.E (w n) (w m) → n = m) :
    ∃ c : ℕ → M, (∀ n, c n ∈ B) ∧ (∀ n, T.tag (c n) = some i) ∧
      (∀ n m, T.E (c n) (c m) → n = m) ∧
      (∀ b ∈ B, T.tag b = some i → ∃ n, T.E b (c n)) := by
  classical
  let F := {x : B // T.tag x.val = some i}
  let R : Setoid F :=
    ⟨fun a b => T.E a.val.val b.val.val,
     fun _ => T.equiv.refl _, fun h => T.equiv.symm h, fun h k => T.equiv.trans h k⟩
  let q : ℕ → Quotient R := fun n => Quotient.mk R ⟨⟨w n, hw n⟩, ht n⟩
  have inj : Function.Injective q := fun n m h => hi n m (Quotient.exact h)
  have := hc.to_subtype
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Quotient R)
  obtain ⟨e⟩ := Function.Embedding.antisymm (⟨q, inj⟩ : ℕ ↪ Quotient R) ⟨g, hg⟩
  refine ⟨fun n => (e n).out.val.val, fun n => (e n).out.val.property,
    fun n => (e n).out.property, ?_, ?_⟩
  · intro n m h
    exact e.injective (Quotient.out_equiv_out.mp h)
  · intro b hb htag
    let x : F := ⟨⟨b, hb⟩, htag⟩
    obtain ⟨n, hn⟩ := e.surjective (Quotient.mk R x)
    refine ⟨n, ?_⟩
    change T.E b (e n).out.val.val
    rw [hn]
    exact T.equiv.symm (Quotient.mk_out (s := R) x)

/-- In the common ambient monster each infinite multiplicity demand has
witnesses. Collect them into one countable elementary submodel and index
each full row of classes by the naturals. The extra countable infinite seed
keeps the submodel infinite also when no rows are requested. -/
theorem simultaneous {M I : Type} [Infinite M] [Countable I] (T : Theory M I)
    (hi : ∀ i : I, ∃ w : ℕ → M, (∀ n, T.tag (w n) = some i) ∧
      ∀ n m, T.E (w n) (w m) → n = m) :
    ∃ A : Reference T (I × ℕ), (∀ i n, A.lab (i,n) = i) ∧ A.B.Infinite := by
  classical
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice hi
  let seed := Infinite.natEmbedding M
  obtain ⟨B, hc, hs, he⟩ := countable_hull T.D (fun _ => T.count _) T.pull
    (Set.range seed ∪ ⋃ i, Set.range (w i))
    ((Set.countable_range _).union (Set.countable_iUnion fun _ => Set.countable_range _))
  have hb : B.Infinite :=
    (Set.infinite_range_of_injective seed.injective).mono (Set.Subset.trans Set.subset_union_left hs)
  have hwB (i : I) (n : ℕ) : w i n ∈ B :=
    hs (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_range_self n⟩))
  obtain ⟨c, h⟩ := Classical.axiomOfChoice fun i =>
    enumerate_classes T B hc i (w i) (hwB i) (hw i).1 (hw i).2
  refine ⟨⟨B, hc, he, fun j => c j.1 j.2, Prod.fst, fun j => (h j.1).1 j.2,
    fun j => (h j.1).2.1 j.2, ?_, ?_⟩, fun _ _ => rfl, hb⟩
  · rintro ⟨i,n⟩ ⟨j,m⟩ hij
    have eq := Option.some.inj <|
      ((h i).2.1 n).symm.trans ((T.invariant hij).trans ((h j).2.1 m))
    subst j
    exact congrArg (Prod.mk i) ((h i).2.2.1 n m hij)
  · intro b hB htag
    cases ht : T.tag b with
    | none => exact (htag ht).elim
    | some i =>
      obtain ⟨n, hn⟩ := (h i).2.2.2 b hB ht
      exact ⟨(i,n), hn⟩

end IU.Ch5

#print axioms IU.Ch5.simultaneous
