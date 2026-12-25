import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Data.Nat.Pairing

/-! InvariantChoice.tex, lines 1994–1997. Code the tagged union of the lists
in the reals. The targets of the separating fields may vary with the tag. -/

namespace InvariantsUniversality.OrbitCompact

open Set MeasureTheory

universe v w

/-- For the converse, any invariant lists in the disjoint-separating fields
suffice. First embed each target in the reals, then embed the tagged pairs.
The resulting single sequence is a Borel reduction to equality of ranges. -/
theorem tagged_range_reduction {X : Type v} [MeasurableSpace X]
    (E : X → X → Prop) {Y : ℕ → Type w}
    [∀ m, MeasurableSpace (Y m)] [∀ m, StandardBorelSpace (Y m)]
    (P : ∀ m, Set (X × Y m)) (f : ∀ m, ℕ → X → Y m)
    (mf : ∀ m j, Measurable (f m j))
    (mem : ∀ m j x, (x, f m j x) ∈ P m)
    (inv : ∀ m x y, E x y → range (fun j => f m j x) = range (fun j => f m j y))
    (sep : ∀ x y, ¬ E x y → ∃ m, Disjoint (Prod.mk x ⁻¹' P m) (Prod.mk y ⁻¹' P m)) :
    ∃ θ : X → ℕ → ℝ, Measurable θ ∧
      ∀ x y, E x y ↔ range (θ x) = range (θ y) := by
  let tag (m : ℕ) (z : Y m) := embeddingReal (ℕ × ℝ) (m, embeddingReal (Y m) z)
  have mt (m : ℕ) : Measurable (tag m) :=
    (measurable_embeddingReal _).comp
      (measurable_const.prodMk (measurable_embeddingReal (Y m)))
  let code (x : X) (p : ℕ × ℕ) := tag p.1 (f p.1 p.2 x)
  have union_eq (x : X) :
      range (code x) = ⋃ m, tag m '' range (fun j => f m j x) := by
    ext r
    constructor
    · rintro ⟨⟨m, j⟩, rfl⟩
      exact mem_iUnion.mpr ⟨m, f m j x, ⟨j, rfl⟩, rfl⟩
    · intro h
      obtain ⟨m, _, ⟨j, rfl⟩, rfl⟩ := mem_iUnion.mp h
      exact ⟨(m, j), rfl⟩
  refine ⟨fun x => code x ∘ Nat.unpair, Measurable.of_eval (fun n =>
    (mt (Nat.unpair n).1).comp (mf _ (Nat.unpair n).2)), ?_⟩
  intro x y
  rw [Nat.surjective_unpair.range_comp, Nat.surjective_unpair.range_comp]
  constructor
  · intro h
    rw [union_eq, union_eq]
    exact iUnion_congr fun m => congrArg (Set.image (tag m)) (inv m x y h)
  · intro h
    by_contra hn
    obtain ⟨m, hd⟩ := sep x y hn
    have hx : code x (m, 0) ∈ range (code y) := h ▸ mem_range_self (m, 0)
    obtain ⟨⟨k, j⟩, he⟩ := hx
    have hp : (k, embeddingReal (Y k) (f k j y)) =
        (m, embeddingReal (Y m) (f m 0 x)) :=
      (measurableEmbedding_embeddingReal (ℕ × ℝ)).injective he
    have hk := (Prod.mk.inj hp).1
    subst k
    have eq := (measurableEmbedding_embeddingReal (Y m)).injective (Prod.mk.inj hp).2
    exact disjoint_left.mp hd (show f m 0 x ∈ Prod.mk x ⁻¹' P m from mem m 0 x)
      (by rw [← eq]; exact mem m j y)

end InvariantsUniversality.OrbitCompact
