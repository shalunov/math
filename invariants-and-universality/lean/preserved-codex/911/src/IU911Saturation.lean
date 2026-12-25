import IU911Detection
import IU911Perm

/-! The two analytic separations in InvariantChoice.tex, lines 1982–1990. -/

namespace InvariantsUniversality.OrbitCompact

open Set Function MeasureTheory TopologicalSpace
open scoped Classical Permutations

universe u v w
variable {X : Type u} {Z : Type v} {Y : Type w} [MulAction (Equiv.Perm ℕ) Z]

/-- The one saturation used by both separations. -/
def saturation (θ : X → Z) : Set Z :=
  range (fun p : Equiv.Perm ℕ × X => p.1 • θ p.2)

/-- Move the base point and retain the original fibre coordinate. -/
def moved (θ : X → Z) (P : Set (X × Y)) : Set (Z × Y) :=
  (fun p : Equiv.Perm ℕ × (X × Y) => (p.1 • θ p.2.1, p.2.2)) '' (Prod.snd ⁻¹' P)

theorem moved_disjoint {E : X → X → Prop} {θ : X → Z}
    (red : ∀ x x', E x x' ↔ ∃ g : Equiv.Perm ℕ, g • θ x = θ x') {P : Set (X × Y)}
    (inv : ∀ x x', E x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P) :
    Disjoint (moved θ P) (moved θ Pᶜ) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨g, x, y⟩, hx, rfl⟩ ⟨⟨h, x', y'⟩, hx', eq⟩
  change (h • θ x', y') = (g • θ x, y) at eq
  obtain ⟨he, rfl⟩ := Prod.mk.inj eq
  have rel : E x x' := (red x x').mpr ⟨h⁻¹ * g, by rw [mul_smul, ← he, inv_smul_smul]⟩
  apply hx'
  change y' ∈ Prod.mk x' ⁻¹' P
  rw [← inv x x' rel]
  exact hx

variable [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Z]
  [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem saturation_analytic (act : Measurable (fun p : Equiv.Perm ℕ × Z => p.1 • p.2))
    {θ : X → Z} (mθ : Measurable θ) : AnalyticSet (saturation θ) := by
  unfold saturation
  rw [← image_univ]
  exact MeasurableSet.univ.analyticSet_image
    (act.comp (measurable_fst.prodMk (mθ.comp measurable_snd)))

theorem moved_analytic (act : Measurable (fun p : Equiv.Perm ℕ × Z => p.1 • p.2))
    {θ : X → Z} (mθ : Measurable θ) {P : Set (X × Y)} (mP : MeasurableSet P) :
    AnalyticSet (moved θ P) :=
  (mP.preimage measurable_snd).analyticSet_image
    ((act.comp (measurable_fst.prodMk (mθ.comp (measurable_fst.comp measurable_snd)))).prodMk
      (measurable_snd.comp measurable_snd))

/-- First Lusin separation. The two moved sets are complementary on S × Y. -/
theorem separate_moved {E : X → X → Prop}
    (act : Measurable (fun p : Equiv.Perm ℕ × Z => p.1 • p.2))
    {θ : X → Z} (mθ : Measurable θ)
    (red : ∀ x x', E x x' ↔ ∃ g : Equiv.Perm ℕ, g • θ x = θ x')
    {P : Set (X × Y)} (mP : MeasurableSet P)
    (inv : ∀ x x', E x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P) :
    ∃ B : Set (Z × Y), MeasurableSet B ∧
      ∀ (g : Equiv.Perm ℕ) x, Prod.mk (g • θ x) ⁻¹' B = Prod.mk x ⁻¹' P := by
  obtain ⟨B, sub, dis, mb⟩ := (moved_analytic act mθ mP).measurablySeparable
    (moved_analytic act mθ mP.compl) (moved_disjoint red inv)
  refine ⟨B, mb, fun g x => ?_⟩
  ext y
  constructor
  · intro h
    by_contra hn
    exact disjoint_left.mp dis ⟨(g, x, y), hn, rfl⟩ h
  · exact fun h => sub ⟨(g, x, y), h, rfl⟩

omit [MeasurableSpace X] [StandardBorelSpace X] in
/-- Second Lusin separation. Keep the first separator on a Borel superset
of exactly the same saturation and empty every other section. -/
theorem separate_bad {θ : X → Z} (aS : AnalyticSet (saturation θ))
    {P : Set (X × Y)} (sP : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P))
    {B : Set (Z × Y)} (mB : MeasurableSet B)
    (agree : ∀ (g : Equiv.Perm ℕ) x, Prod.mk (g • θ x) ⁻¹' B = Prod.mk x ⁻¹' P) :
    ∃ T : Set Z, MeasurableSet T ∧ saturation θ ⊆ T ∧
      (∀ z ∈ T, IsSigmaCompact (Prod.mk z ⁻¹' B)) ∧
      (∀ z, IsSigmaCompact (Prod.mk z ⁻¹' (B ∩ Prod.fst ⁻¹' T))) ∧
      ∀ (g : Equiv.Perm ℕ) x,
        Prod.mk (g • θ x) ⁻¹' (B ∩ Prod.fst ⁻¹' T) = Prod.mk x ⁻¹' P := by
  have dis : Disjoint (saturation θ) {z | ¬ IsSigmaCompact (Prod.mk z ⁻¹' B)} := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨g, x⟩, rfl⟩ bad
    apply bad
    change IsSigmaCompact (Prod.mk (g • θ x) ⁻¹' B)
    rw [agree]
    exact sP x
  obtain ⟨T, sub, good, mt⟩ := aS.measurablySeparable (analytic_bad_sections mB) dis
  have sigma (z : Z) (hz : z ∈ T) : IsSigmaCompact (Prod.mk z ⁻¹' B) :=
    by_contra fun bad => disjoint_left.mp good bad hz
  have keep (z : Z) (hz : z ∈ T) :
      Prod.mk z ⁻¹' (B ∩ Prod.fst ⁻¹' T) = Prod.mk z ⁻¹' B :=
    Set.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  refine ⟨T, mt, sub, sigma, ?_, fun g x => (keep _ (sub ⟨(g, x), rfl⟩)).trans (agree g x)⟩
  intro z
  by_cases hz : z ∈ T
  · rw [keep z hz]
    exact sigma z hz
  · have empty : Prod.mk z ⁻¹' (B ∩ Prod.fst ⁻¹' T) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => hz h.2
    rw [empty]
    exact isSigmaCompact_empty

end InvariantsUniversality.OrbitCompact
