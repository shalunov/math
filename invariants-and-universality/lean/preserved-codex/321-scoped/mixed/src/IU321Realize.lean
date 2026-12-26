import IU321BorelShape

/-! The ZFC realization step after a shape-invariant equivalence has been
established. The quotient below is just the answer type of the resulting
family. No finite meet algebra is defined or assumed in the mixed producer. -/

open Set Function

namespace IU321

universe u

variable {I : Type u} (n : I → ℕ)

abbrev TaggedTuple := Σ i : I, Fin (n i) ↪ Xh

/-- Each original map has the requested domain of distinct infinite
countable arguments. The same answer family works on every shape-preserving
embedding. Equivalence and invariance for particular rules require their
own proofs. -/
theorem realize_borel_equivalence (R : TaggedTuple n → TaggedTuple n → Prop)
    (heq : Equivalence R)
    (hshape : ∀ (i j : I) (s s' : Fin (n i) ↪ Xh) (t t' : Fin (n j) ↪ Xh),
      shape (joint s t) = shape (joint s' t') →
        (R ⟨i, s⟩ ⟨j, t⟩ ↔ R ⟨i, s'⟩ ⟨j, t'⟩)) :
    ∃ (Y : Type u) (f : ∀ i, (Fin (n i) ↪ X) → Y), MixedBorel n f ∧
      ∀ (e : Xh ↪ X), PreservesShapes e →
        ∀ (i j : I) (s : Fin (n i) ↪ Xh) (t : Fin (n j) ↪ Xh),
          f i (s.trans e) = f j (t.trans e) ↔ R ⟨i, s⟩ ⟨j, t⟩ := by
  let q : Setoid (TaggedTuple n) := ⟨R, heq⟩
  let g : ∀ i, (Fin (n i) ↪ Xh) → Quotient q := fun i s => Quotient.mk q ⟨i, s⟩
  have key (i j) (s : Fin (n i) ↪ Xh) (t : Fin (n j) ↪ Xh) :
      g i s = g j t ↔ R ⟨i, s⟩ ⟨j, t⟩ := @Quotient.eq _ q _ _
  have hg : ByJointShape n g := by
    intro i j s s' t t' hs
    rw [key, key]
    exact hshape i j s s' t t' hs
  exact ⟨Quotient q, restrictRule n g, mixedBorel_restrictRule n g hg,
    fun _ he i j s t => (restrictRule_same_copy n g hg he i j s t).trans (key i j s t)⟩

/-- Finiteness already follows from the finite number of joint shapes,
even before imposing the equivalence laws. -/
theorem finite_shape_rules (m l : ℕ) :
    {R : Set ((Fin m ↪ Xh) × (Fin l ↪ Xh)) |
      ∀ a b, shape (joint a.1 a.2) = shape (joint b.1 b.2) → (a ∈ R ↔ b ∈ R)}.Finite := by
  let S : (Fin m ↪ Xh) × (Fin l ↪ Xh) → Set (Set (Fin m ⊕ Fin l)) :=
    fun a => shape (joint a.1 a.2)
  apply (finite_range (Set.preimage S)).subset
  intro R h
  refine ⟨S '' R, ?_⟩
  ext a
  constructor
  · rintro ⟨b, hb, he⟩
    exact (h b a he).mp hb
  · exact fun ha => ⟨a, ha, rfl⟩

/-- In particular, for a single fixed tag the equalities that occur on
copies produced by the mixed theorem lie in one finite set of relations.
The bound is uniform in the answer type. -/
theorem finite_on_copies (m : ℕ) :
    ∃ T : Set (Set ((Fin m ↪ Xh) × (Fin m ↪ Xh))), T.Finite ∧
      ∀ {Y : Type u} (f : (Fin m ↪ X) → Y) (e : Xh ↪ X),
        MixedOn (fun _ : Unit => m) (fun _ => f) e →
          {a | f (a.1.trans e) = f (a.2.trans e)} ∈ T := by
  refine ⟨_, finite_shape_rules m m, ?_⟩
  intro Y f e h a b
  exact h () () a.1 b.1 a.2 b.2

end IU321
