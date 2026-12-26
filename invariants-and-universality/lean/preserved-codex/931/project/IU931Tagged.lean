import IU931Finite
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! The tagged countable-range classifier in the product arm of §9.3.1. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set MeasureTheory MeasureCategory

universe u v

/-- List precisely the real codes of the members of the target class.
The reducing map itself need not be injective. -/
private theorem class_codes {T : Type u} [MeasurableSpace T] {F : Setoid T}
    (h : EC.{u,v} F) :
    ∃ a : T → ℕ → ℝ, Measurable a ∧
      ∀ x y, F x y ↔ range (a x) = range (a y) := by
  obtain ⟨Z, mZ, sZ, R, f, d, hc⟩ := h
  obtain ⟨e, _, me, he, _, _⟩ :=
    LusinNovikov.exists_borel_class_enumerator_and_reanchor R R.iseqv d.target hc
  obtain ⟨b, mb⟩ := exists_measurableEmbedding_real Z
  let a (x : T) (i : ℕ) := b (e i (f x))
  have codes (x : T) : range (a x) = b '' {w | R (f x) w} := by
    ext t
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, (he _ _).mpr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i, rfl⟩ := (he (f x) w).mp hw
      exact ⟨i, rfl⟩
  refine ⟨a, measurable_pi_iff.mpr (fun i => mb.measurable.comp ((me i).comp d.borel)), ?_⟩
  intro x y
  rw [d.rel, codes, codes, mb.injective.image_injective.eq_iff]
  constructor
  · intro hxy
    exact Set.ext fun _ => ⟨fun h => R.trans (R.symm hxy) h, fun h => R.trans hxy h⟩
  · intro heq
    exact (Set.ext_iff.mp heq (f y)).mpr (R.refl _)

/-- Tag every member with its coordinate before combining the lists.
Membership of a tagged real reads back exactly one coordinate's class codes. -/
theorem tagged_classifier {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)]
    [∀ n, StandardBorelSpace (X n)] {E : ∀ n, Setoid (X n)}
    (h : ∀ n, EC.{u,v} (E n)) :
    ∃ c : ((n : ℕ) → X n) → ℕ → ℝ, Measurable c ∧
      ∀ x y, productRel E x y ↔ range (c x) = range (c y) := by
  choose a ma ha using fun n => class_codes (h n)
  obtain ⟨tag, mt⟩ := exists_measurableEmbedding_real (ℕ × ℝ)
  let entries (x : ∀ n, X n) (p : ℕ × ℕ) := (p.1, a p.1 (x p.1) p.2)
  let c (x : ∀ n, X n) := tag ∘ entries x ∘ Nat.unpair
  have mc : Measurable c := by
    refine measurable_pi_iff.mpr fun k => ?_
    let p := Nat.unpair k
    exact mt.measurable.comp (measurable_const.prodMk
      ((measurable_pi_apply p.2).comp ((ma p.1).comp (measurable_pi_apply p.1))))
  have codes (x : ∀ n, X n) :
      range (c x) = tag '' {p : ℕ × ℝ | p.2 ∈ range (a p.1 (x p.1))} := by
    unfold c
    rw [Set.range_comp, Nat.surjective_unpair.range_comp]
    apply congrArg (Set.image tag)
    ext ⟨n, t⟩
    constructor
    · rintro ⟨⟨j, i⟩, he⟩
      change (j, a j (x j) i) = (n, t) at he
      cases he
      exact ⟨i, rfl⟩
    · change t ∈ range (a n (x n)) → _
      rintro ⟨i, rfl⟩
      exact ⟨(n, i), rfl⟩
  refine ⟨c, mc, fun x y => ?_⟩
  rw [codes, codes, mt.injective.image_injective.eq_iff]
  constructor
  · intro hxy
    ext ⟨n, t⟩
    exact Set.ext_iff.mp ((ha n _ _).mp (hxy n)) t
  · intro heq n
    exact (ha n _ _).mpr (Set.ext fun t => Set.ext_iff.mp heq (n, t))

end InvariantsUniversality.ProductsAndOrbit931
