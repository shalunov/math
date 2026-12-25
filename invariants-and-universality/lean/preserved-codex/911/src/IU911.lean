import IU911Pullback
import IU911Tagged
import IU911Tests
import Mathlib.Tactic.TFAE

/-! InvariantChoice.tex, Theorem 9.1.1 (inv:coset), lines 1932–2018. -/

namespace InvariantsUniversality.OrbitCompact

open Set TopologicalSpace Filter Topology

universe u v w
variable {X : Type u} [MeasurableSpace X]

/-- Countable choice from every invariant Borel field of nonempty sigma-compact sections. -/
def KChoice (E : X → X → Prop) : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)), MeasurableSet P → FieldInvariant E P →
    (∀ x, (Prod.mk x ⁻¹' P).Nonempty ∧ IsSigmaCompact (Prod.mk x ⁻¹' P)) →
    ∃ f : ℕ → X → Y, (∀ j, Measurable (f j)) ∧ (∀ j x, (x, f j x) ∈ P) ∧
      ∀ x y, E x y → range (fun j => f j x) = range (fun j => f j y)

/-- Borel reduction to equality of the ranges of sequences of real numbers. -/
def BelowEqualPlus (E : X → X → Prop) : Prop :=
  ∃ θ : X → ℕ → ℝ, Measurable θ ∧ ∀ x y, E x y ↔ range (θ x) = range (θ y)

/-- Empty sections and empty pieces allowed. -/
def CompactDecomposition (E : X → X → Prop) : Prop :=
  ∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)), MeasurableSet P → FieldInvariant E P →
    (∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P)) → Decomposes E P

/-- The targets of the countably many separating fields may vary. -/
def SeparatingFields (E : X → X → Prop) : Prop :=
  ∃ (Y : ℕ → Type v) (_ : ∀ m, TopologicalSpace (Y m)) (_ : ∀ m, PolishSpace (Y m))
    (_ : ∀ m, MeasurableSpace (Y m)) (_ : ∀ m, BorelSpace (Y m)) (P : ∀ m, Set (X × Y m)),
    (∀ m, MeasurableSet (P m)) ∧ (∀ m, FieldInvariant E (P m)) ∧
    (∀ m x, (Prod.mk x ⁻¹' P m).Nonempty ∧ IsSigmaCompact (Prod.mk x ⁻¹' P m)) ∧
    ∀ x y, ¬ E x y → ∃ m, Disjoint (Prod.mk x ⁻¹' P m) (Prod.mk y ⁻¹' P m)

theorem separating_of_fixed {E : X → X → Prop} {Y : Type v}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (h : HasDisjointFields E Y) : SeparatingFields.{u,v} E := by
  obtain ⟨P, mp, sp, inv, sep⟩ := h
  exact ⟨fun _ => Y, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, P, mp, inv, sp, sep⟩

theorem below_of_choice {E : X → X → Prop} (sep : SeparatingFields.{u,v} E)
    (k : KChoice.{u,v} E) : BelowEqualPlus E := by
  obtain ⟨Y, top, pol, ms, bor, P, mp, inv, sp, dis⟩ := sep
  choose f mf mem same using fun m => k (Y m) (P m) (mp m) (inv m) (sp m)
  exact tagged_range_reduction E P f mf mem same dis

theorem choice_of_all_decompositions {E : X → X → Prop}
    (d : CompactDecomposition.{u,v} E) : KChoice.{u,v} E := by
  intro Y top pol ms bor P mp inv sp
  exact choice_of_decomposition (d Y P mp inv (fun x => (sp x).2)) fun x => (sp x).1

variable [StandardBorelSpace X]

theorem decomposition_of_classifiable {E : X → X → Prop} (h : Classifiable E) :
    CompactDecomposition.{u,v} E := by
  intro Y top pol ms bor P mp inv sp
  exact invariant_compact_decomposition h mp inv sp

/-- The four clauses in the order printed at lines 1948–1953. -/
theorem four_way {E : X → X → Prop} (sep : SeparatingFields.{u,v} E) :
    List.TFAE [KChoice.{u,v} E, BelowEqualPlus E, Classifiable E,
      CompactDecomposition.{u,v} E] := by
  tfae_have 1 → 2 := below_of_choice sep
  tfae_have 2 → 3 := by
    rintro ⟨θ, mθ, red⟩
    exact ranges_to_structures E θ mθ red
  tfae_have 3 → 4 := decomposition_of_classifiable
  tfae_have 4 → 1 := choice_of_all_decompositions
  tfae_finish

/-- The cube tests supply the separating hypothesis itself. -/
theorem four_way_asymptotic {E : X → X → Prop}
    {M : ℕ → Type w} [∀ n, MetricSpace (M n)] [∀ n, SeparableSpace (M n)]
    [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
    (θ : ∀ n, X → M n) (mθ : ∀ n, Measurable (θ n))
    (red : ∀ x y, E x y ↔ Tendsto (fun n => dist (θ n x) (θ n y)) atTop (𝓝 0)) :
    List.TFAE [KChoice.{u,0} E, BelowEqualPlus E, Classifiable E,
      CompactDecomposition.{u,0} E] :=
  four_way (separating_of_fixed (asymptotic_separating_fields θ mθ red))

theorem four_way_c0 {E : X → X → Prop} (θ : X → ℕ → ℝ) (mθ : Measurable θ)
    (red : ∀ x y, E x y ↔ Tendsto (fun n => θ x n - θ y n) atTop (𝓝 0)) :
    List.TFAE [KChoice.{u,0} E, BelowEqualPlus E, Classifiable E,
      CompactDecomposition.{u,0} E] :=
  four_way (separating_of_fixed (c0_separating_fields θ mθ red))

/-- Invariant compact decomposition, Theorem 9.1.1. The first implication
does not require separating fields. The proof also works without a separate
Borelness assumption on E. The concrete tests use the fixed compact cube. -/
theorem printed_9_1_1 (E : X → X → Prop) :
    (Classifiable E → CompactDecomposition.{u,v} E) ∧
    (SeparatingFields.{u,v} E → List.TFAE
      [KChoice.{u,v} E, BelowEqualPlus E, Classifiable E, CompactDecomposition.{u,v} E]) ∧
    (∀ (M : ℕ → Type w) [∀ n, MetricSpace (M n)] [∀ n, SeparableSpace (M n)]
      [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)] (θ : ∀ n, X → M n),
      (∀ n, Measurable (θ n)) →
      (∀ x y, E x y ↔ Tendsto (fun n => dist (θ n x) (θ n y)) atTop (𝓝 0)) →
      HasDisjointFields E TestCube) ∧
    (∀ θ : X → ℕ → ℝ, Measurable θ →
      (∀ x y, E x y ↔ Tendsto (fun n => θ x n - θ y n) atTop (𝓝 0)) →
      HasDisjointFields E TestCube) := by
  refine ⟨decomposition_of_classifiable, four_way, ?_, c0_separating_fields⟩
  intro M met sep ms bor θ mθ red
  exact asymptotic_separating_fields θ mθ red

end InvariantsUniversality.OrbitCompact
