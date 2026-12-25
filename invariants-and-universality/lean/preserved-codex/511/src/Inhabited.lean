import Codes
import Hull
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! Independent-Classes.tex, ind:thm:class, lines 42–47 and 60–66. -/

namespace IU.Ch5

/-- An infinite marked class has a countably infinite elementary copy in its
induced language. Include the class parameter and a countably infinite seed
in the elementary hull, then take the part of that hull inside the class. -/
theorem exists_component {M I : Type} (T : Theory M I) {i : I} {c : M}
    (hc : T.tag c = some i) (hi : {x | T.E x c}.Infinite) : Nonempty (Component T i) := by
  classical
  let seed := hi.natEmbedding
  let a : ℕ → M := fun n => (seed n).val
  obtain ⟨B, hB, hs, he⟩ := countable_hull T.D (fun _ => T.count _) T.pull
    (insert c (Set.range a)) ((Set.countable_range a).insert c)
  let C := B ∩ {x | T.E x c}
  have : Countable C := (hB.mono (show C ⊆ B from Set.inter_subset_left)).to_subtype
  let w : ℕ → C := fun n => ⟨a n, hs (Or.inr (Set.mem_range_self n)), (seed n).property⟩
  have hw : Function.Injective w := by
    intro n m h
    apply seed.injective
    apply Subtype.ext
    exact congrArg (fun y : C => y.val) h
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat C
  obtain ⟨e⟩ := Function.Embedding.antisymm (⟨w, hw⟩ : ℕ ↪ C) ⟨g, hg⟩
  let f : ℕ → M := fun n => (e n).val
  refine ⟨⟨diagram T f, c, hc, f,
    ⟨Subtype.val_injective.comp e.injective, fun n => (e n).property.2, ?_⟩, rfl⟩⟩
  rintro α _ P hP x ⟨y, hy, hp⟩
  let u := plug c (f ∘ x)
  have hu : ∀ j, u j ∈ B := by
    rintro (_ | j)
    · exact hs (Or.inl rfl)
    · exact (e (x j)).property.1
  let Q (z : Option (Option α) → M) :=
    T.E (z none) (z (some none)) ∧ P (z ∘ Option.map some)
  have hQ : Q ∈ T.D (Option (Option α)) :=
    T.conj (T.defined none (some none)) (T.pull hP (Option.map some))
  have eq (b : M) : plug b u ∘ Option.map some = plug b (f ∘ x) := by
    funext j
    cases j <;> rfl
  have iffQ (b : M) : Q (plug b u) ↔ T.E b c ∧ P (plug b (f ∘ x)) := by
    unfold Q
    rw [eq]
    rfl
  obtain ⟨b, hb, hq⟩ := he _ Q hQ u hu ⟨y, (iffQ y).mpr ⟨hy, hp⟩⟩
  obtain ⟨hbc, hbp⟩ := (iffQ b).mp hq
  obtain ⟨n, hn⟩ := e.surjective ⟨b, hb, hbc⟩
  have hfn : f n = b := congrArg Subtype.val hn
  exact ⟨n, hfn.symm ▸ hbp⟩

end IU.Ch5

#print axioms IU.Ch5.exists_component
