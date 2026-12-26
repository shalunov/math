import IU931Orbit
import IU931Finite

/-! The essentially countable orbit argument with the Polish realization
step isolated. The realization input is independent of any reduction. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set TopologicalSpace MeasureTheory Filter

universe u v w

/-- Simultaneous realization of the nonmeager Vaught transforms of a
countable family of Borel sets, for the original action on its own carrier. -/
def VaughtRealization (G : Type w) [Group G] [TopologicalSpace G] [PolishSpace G]
    (X : Type u) [MeasurableSpace X] [MulAction G X] : Prop :=
  ∀ D : Set (Set X), D.Countable → (∀ A ∈ D, MeasurableSet A) →
    ∃ t : TopologicalSpace X, @PolishSpace X t ∧ @BorelSpace X t ‹MeasurableSpace X› ∧
      @ContinuousSMul G X _ ‹TopologicalSpace G› t ∧
      ∀ A ∈ D, ∀ W ∈ countableBasis G,
        @IsOpen X t {x : X | ¬ IsMeagre ({g : G | g • x ∈ A} ∩ W)}

variable {G : Type w} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
    {X : Type u} [MeasurableSpace X] [MulAction G X]
    {Z : Type v} [MeasurableSpace Z] [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z]
    {R : Setoid Z} {f : X → Z}

omit [IsTopologicalGroup G] in
/-- A Borel orbit map into a countable class is constant modulo meager sets
on a nonempty open patch. -/
private theorem orbit_patch [TopologicalSpace X] [BorelSpace X] [ContinuousSMul G X]
    (d : MeasureCategory.Reduction (orbitRel G) R f)
    (hc : ∀ z, {w | R z w}.Countable) (x : X) :
    ∃ z, R (f x) z ∧ ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧
      IsMeagre {g : G | g ∈ U ∧ f (g • x) ≠ z} := by
  let A (z : Z) := {g : G | f (g • x) = z}
  have hn : ∃ z, R (f x) z ∧ ¬ IsMeagre (A z) := by
    by_contra! h
    apply not_isMeagre_of_isOpen (isOpen_univ (X := G)) univ_nonempty
    refine (isMeagre_biUnion (f := A) (hc (f x)) h).mono ?_
    intro g _
    exact mem_iUnion₂.mpr ⟨f (g • x), (d.rel _ _).mp ⟨g, rfl⟩, rfl⟩
  obtain ⟨z, hz, hA⟩ := hn
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have c : Continuous (fun g : G => g • x) := continuous_id.smul continuous_const
  have mA : MeasurableSet (A z) := (measurableSet_singleton z).preimage (d.borel.comp c.measurable)
  obtain ⟨U, ho, he⟩ := mA.baireMeasurableSet.residualEq_isOpen
  have he' := eventuallyEqSet_iff.mp he
  refine ⟨z, hz, U, ho, ?_, ?_⟩
  · by_contra hn
    exact hA (he'.mono fun g hg hmem => hn ⟨g, hg.mp hmem⟩)
  · exact he'.mono fun _ hg hmem => hmem.2 (hg.mpr hmem.1)

/-- Only the basic target pullbacks and basic open windows in the group
are needed. All closures here use the given continuous realization. -/
theorem bounded_of_open_tests [TopologicalSpace X] [BorelSpace X] [ContinuousSMul G X]
    (d : MeasureCategory.Reduction (orbitRel G) R f)
    (hc : ∀ z, {w | R z w}.Countable)
    (tests : ∀ O ∈ countableBasis Z, ∀ W ∈ countableBasis G,
      IsOpen {y : X | ¬ IsMeagre ({t : G | f (t • y) ∈ O} ∩ W)}) (x : X) :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      closure ((fun g : G => g • x) '' V) ⊆ {y | orbitRel G x y} := by
  obtain ⟨z, hz, U, ho, ⟨g, hg⟩, hbad⟩ := orbit_patch d hc x
  obtain ⟨W₀, V, oW₀, oV, hgW, h1, sub⟩ :=
    isOpen_prod_iff.mp (ho.preimage continuous_mul) g 1 (by simpa using hg)
  obtain ⟨W, bW, hg', subW⟩ :=
    (isBasis_countableBasis G).exists_subset_of_mem_open hgW oW₀
  refine ⟨V, oV, h1, ?_⟩
  intro y hy
  have small (O : Set Z) (bO : O ∈ countableBasis Z) (hzO : z ∉ O) :
      IsMeagre ({t : G | f (t • y) ∈ O} ∩ W) := by
    by_contra hlarge
    apply (closure_minimal _ (tests O bO W bW).isClosed_compl hy) hlarge
    rintro _ ⟨v, hv, rfl⟩ hn
    apply hn
    refine (hbad.preimage_of_isOpenMap (continuous_id.mul continuous_const)
      (isOpenMap_mul_right v)).mono ?_
    rintro t ⟨ht, htW⟩
    refine ⟨sub (show (t, v) ∈ W₀ ×ˢ V from ⟨subW htW, hv⟩), ?_⟩
    change f ((t * v) • x) ≠ z
    rw [mul_smul]
    exact fun e => hzO (e ▸ (show f (t • v • x) ∈ O from ht))
  let D := {O ∈ countableBasis Z | z ∉ O}
  have cD : D.Countable := (countable_countableBasis Z).mono fun _ h => h.1
  have hsmall := isMeagre_biUnion (f := fun O => {t : G | f (t • y) ∈ O} ∩ W)
    cD (fun O hO => small O hO.1 hO.2)
  have some_t : ∃ t : G, f (t • y) = z := by
    by_contra! hn
    apply not_isMeagre_of_isOpen ((isBasis_countableBasis G).isOpen bW) ⟨g, hg'⟩
    apply hsmall.mono
    intro t ht
    obtain ⟨O, bO, htO, hsub⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open
      (show f (t • y) ∈ ({z} : Set Z)ᶜ from hn t) isOpen_compl_singleton
    exact mem_iUnion₂.mpr ⟨O, ⟨bO, fun h => hsub h rfl⟩, htO, ht⟩
  obtain ⟨t, ht⟩ := some_t
  have ex : orbitRel G x (t • y) := (d.rel _ _).mpr (ht.symm ▸ hz)
  exact (orbitRel G).trans ex ((orbitRel G).symm ⟨t, rfl⟩)

/-- Conditional only on the ordinary action realization principle. -/
theorem ec_gbounded (realize : VaughtRealization G X)
    (h : EC.{u,v} (orbitRel G (X := X))) : GBounded G X := by
  obtain ⟨Z, mZ, sZ, R, f, d, hc⟩ := h
  let := upgradeStandardBorel Z
  let D := (fun O : Set Z => f ⁻¹' O) '' countableBasis Z
  have md : ∀ A ∈ D, MeasurableSet A := by
    rintro _ ⟨O, hO, rfl⟩
    exact ((isBasis_countableBasis Z).isOpen hO).measurableSet.preimage d.borel
  obtain ⟨t, pX, bX, cX, tests⟩ := realize D ((countable_countableBasis Z).image _) md
  exact ⟨t, pX, bX, cX, bounded_of_open_tests d hc fun O hO => tests _ ⟨O, hO, rfl⟩⟩

end InvariantsUniversality.ProductsAndOrbit931
