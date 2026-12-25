import IU911RangeAction

/-! Countable relational structures on ℕ in the classification clauses of §9.1.1.
The model and isomorphism definitions follow IURelationalModelPermutationStock. -/

namespace InvariantsUniversality.OrbitCompact

open Set Function MeasurableSpace
open scoped Permutations RangeAction

/-- All interpretations of countably many relations of prescribed finite arities. -/
abbrev RelModel (arity : ℕ → ℕ) := (Σ i : ℕ, Fin (arity i) → ℕ) → Bool

/-- A single bijection of the domain must preserve every relation in both directions. -/
def RelIso (arity : ℕ → ℕ) (M N : RelModel arity) : Prop :=
  ∃ g : Equiv.Perm ℕ, ∀ (i : ℕ) (u : Fin (arity i) → ℕ), M ⟨i, u⟩ = N ⟨i, g ∘ u⟩

variable {X : Type*} [MeasurableSpace X]

def Classifiable (E : X → X → Prop) : Prop :=
  ∃ arity : ℕ → ℕ, ∃ f : X → RelModel arity,
    Measurable f ∧ ∀ x y, E x y ↔ RelIso arity (f x) (f y)

namespace Relations

/-- Relabel a model by pulling the tuple of arguments back along the permutation. -/
scoped instance relabel (arity : ℕ → ℕ) : MulAction (Equiv.Perm ℕ) (RelModel arity) where
  smul g M := fun t => M ⟨t.1, g.symm ∘ t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem continuous_relabel (arity : ℕ → ℕ) :
    Continuous (fun p : Equiv.Perm ℕ × RelModel arity => p.1 • p.2) := by
  apply continuous_pi
  rintro ⟨i, t⟩
  have ev : Continuous (fun p : RelModel arity × (Fin (arity i) → ℕ) => p.1 ⟨i, p.2⟩) :=
    continuous_prod_of_discrete_right.mpr fun v => continuous_apply (⟨i, v⟩ : Σ j : ℕ, Fin (arity j) → ℕ)
  have pull : Continuous (fun g : Equiv.Perm ℕ => g.symm ∘ t) :=
    continuous_pi fun j => (continuous_apply (t j)).comp Permutations.backward
  exact ev.comp (continuous_snd.prodMk (pull.comp continuous_fst))

theorem iso_iff_orbit (arity : ℕ → ℕ) (M N : RelModel arity) :
    RelIso arity M N ↔ ∃ g : Equiv.Perm ℕ, g • M = N := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, funext fun ⟨i, t⟩ => ?_⟩
    change M ⟨i, g.symm ∘ t⟩ = N ⟨i, t⟩
    rw [hg, ← comp_assoc, g.self_comp_symm, id_comp]
  · rintro ⟨g, rfl⟩
    refine ⟨g, fun i t => ?_⟩
    change M ⟨i, t⟩ = M ⟨i, g.symm ∘ g ∘ t⟩
    rw [← comp_assoc, g.symm_comp_self, id_comp]

/-- Predicate i reads bit i of the code of the real at the given domain element. -/
def unary (c : ℝ → ℕ → Bool) (a : ℕ → ℝ) : RelModel (fun _ => 1) :=
  fun t => c (a (t.2 0)) t.1

theorem measurable_unary {c : ℝ → ℕ → Bool} (hc : Measurable c) :
    Measurable (unary c) := by
  apply Measurable.of_eval
  intro t
  exact (measurable_pi_apply t.1).comp (hc.comp (measurable_pi_apply (t.2 0)))

theorem injective_unary {c : ℝ → ℕ → Bool} (hc : Injective c) :
    Injective (unary c) := by
  intro a b h
  funext n
  apply hc
  funext i
  exact congrFun h ⟨i, fun _ => n⟩

theorem unary_iso_iff {c : ℝ → ℕ → Bool} (hc : Injective c) (a b : ℕ → ℝ) :
    RelIso (fun _ => 1) (unary c a) (unary c b) ↔ ∃ g : Equiv.Perm ℕ, g • a = b := by
  rw [iso_iff_orbit]
  exact exists_congr fun g => (injective_unary hc).eq_iff (a := g • a) (b := b)

end Relations

open scoped Relations

/-- The models in a classification form a standard Borel space with a
jointly continuous relabeling action. -/
theorem classifiable_action (E : X → X → Prop) (h : Classifiable E) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
      (_ : MulAction (Equiv.Perm ℕ) Z) (f : X → Z),
      Measurable (fun p : Equiv.Perm ℕ × Z => p.1 • p.2) ∧ Measurable f ∧
      ∀ x y, E x y ↔ ∃ g : Equiv.Perm ℕ, g • f x = f y := by
  obtain ⟨arity, f, mf, red⟩ := h
  exact ⟨RelModel arity, inferInstance, inferInstance, Relations.relabel arity, f,
    (Relations.continuous_relabel arity).measurable, mf,
    fun x y => (red x y).trans (Relations.iso_iff_orbit arity _ _)⟩

/-- Equality of ranges is classifiable already by countably many unary relations.
Infinite repetition eliminates dependence on the original multiplicities. -/
theorem ranges_to_structures (E : X → X → Prop) (θ : X → ℕ → ℝ) (hθ : Measurable θ)
    (red : ∀ x y, E x y ↔ range (θ x) = range (θ y)) : Classifiable E := by
  obtain ⟨c, mc, ic⟩ := measurable_injection_nat_bool_of_countablySeparated ℝ
  refine ⟨fun _ => 1, Relations.unary c ∘ RangeAction.expand ∘ θ,
    (Relations.measurable_unary mc).comp (RangeAction.continuous_expand.measurable.comp hθ), ?_⟩
  intro x y
  exact ((red x y).trans (RangeAction.range_iff _ _)).trans
    (Relations.unary_iso_iff ic _ _).symm

end InvariantsUniversality.OrbitCompact
