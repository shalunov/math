import IU911Orbit
import IU911Saturation
import IU911Structures
import IU911Selection

/-! Invariant compact decomposition via an actual Borel S∞ reduction. -/

namespace InvariantsUniversality.OrbitCompact

open Set Function TopologicalSpace MeasureTheory
open scoped Permutations

universe u v w
variable {X : Type u} [MeasurableSpace X] {Y : Type w} [TopologicalSpace Y]

def FieldInvariant (E : X → X → Prop) (P : Set (X × Y)) : Prop :=
  ∀ x x', E x x' → Prod.mk x ⁻¹' P = Prod.mk x' ⁻¹' P

/-- The printed conclusion, allowing the empty compact. -/
def Decomposes (E : X → X → Prop) (P : Set (X × Y)) : Prop :=
  ∃ C : ℕ → X → Compacts Y,
    (∀ j, @Measurable X (Compacts Y) _ (borel _) (C j)) ∧
    (∀ x, (⋃ j, (C j x : Set Y)) = Prod.mk x ⁻¹' P) ∧
    ∀ x x', E x x' → range (fun j => C j x) = range (fun j => C j x')

variable [StandardBorelSpace X] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {Z : Type v} [MeasurableSpace Z] [StandardBorelSpace Z] [MulAction (Equiv.Perm ℕ) Z]

/-- The same θ moves both graphs, defines the saturated parameter set,
and pulls back the V0 enumeration. The extension agrees on the saturation.
Only its sections there are used for the orbitwise cover. -/
theorem decomposition_of_reduction {E : X → X → Prop}
    (act : Measurable (fun p : Equiv.Perm ℕ × Z => p.1 • p.2))
    {θ : X → Z} (mθ : Measurable θ)
    (red : ∀ x x', E x x' ↔ ∃ g : Equiv.Perm ℕ, g • θ x = θ x')
    {P : Set (X × Y)} (mP : MeasurableSet P) (inv : FieldInvariant E P)
    (sP : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P)) : Decomposes E P := by
  let := upgradeStandardBorel Z
  obtain ⟨B, mb, agree⟩ := separate_moved act mθ red mP inv
  obtain ⟨T, mt, _, _, sigma, still⟩ :=
    separate_bad (saturation_analytic act mθ) sP mb agree
  let Q := B ∩ Prod.fst ⁻¹' T
  have mq : MeasurableSet Q := mb.inter (mt.preimage measurable_fst)
  have atθ (x : X) : Prod.mk (θ x) ⁻¹' Q = Prod.mk x ⁻¹' P := by
    simpa only [one_smul] using still 1 x
  obtain ⟨D, U, e, _, _, _, _, _, _, _, _, _, mg, comp, _, cov, hr⟩ :=
    orbit_compact_decomposition_local act mq sigma
  let C (j : ℕ) (z : Z) : Compacts Y := ⟨family D e j z, comp j z⟩
  refine ⟨fun j x => C j (θ x), fun j => (vietoris_measurable (mg j) (comp j)).comp mθ,
    fun x => ?_, fun x x' he => ?_⟩
  · exact (cov (θ x) (fun g => (still g x).trans (atθ x).symm)).trans (atθ x)
  · obtain ⟨g, hg⟩ := (red x x').mp he
    dsimp only
    rw [← hg]
    apply (Set.image_injective.mpr (show Injective ((↑) : Compacts Y → Set Y) from
      SetLike.coe_injective))
    rw [← range_comp, ← range_comp]
    exact (hr g (θ x)).symm

/-- Lines 1932–1942, with classification by isomorphism of countable
relational structures as input. The argument does not need E itself to be Borel. -/
theorem invariant_compact_decomposition {E : X → X → Prop} (h : Classifiable E)
    {P : Set (X × Y)} (mP : MeasurableSet P) (inv : FieldInvariant E P)
    (sP : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P)) : Decomposes E P := by
  obtain ⟨Z, mz, sz, action, θ, act, mθ, red⟩ := classifiable_action E h
  exact decomposition_of_reduction act mθ red mP inv sP

omit [StandardBorelSpace X] in
/-- The countable choice implication uses nonemptiness only here. -/
theorem choice_of_decomposition {E : X → X → Prop} {P : Set (X × Y)}
    (d : Decomposes E P) (ne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty) :
    ∃ f : ℕ → X → Y, (∀ j, Measurable (f j)) ∧ (∀ j x, (x, f j x) ∈ P) ∧
      ∀ x x', E x x' → range (fun j => f j x) = range (fun j => f j x') := by
  obtain ⟨C, mc, cov, inv⟩ := d
  exact invariant_list_of_compacts E ne C mc cov inv

end InvariantsUniversality.OrbitCompact
