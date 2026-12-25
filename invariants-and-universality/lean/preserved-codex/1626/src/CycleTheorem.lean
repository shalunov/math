module
public import CycleFactors
public import CycleUnary
public import CycleNecessity

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function Set MeasureTheory Coordinates SuccessiveRoots LevelDivision LevelDivision.Code BorelTensors
open KunenBorel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000

variable {I J K : Type} [Countable J] {n : J → ℕ}
    {src : ∀ j, Fin (n j + 1) → I} {out : J → I}

/-- The construction in the chapter's infinite-cardinal convention. -/
theorem universal_of_kunen (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum)
    (hK : Kunen K) : Universal K n src out := by
  let _ := baddL.std
  apply sorted_iteration baddL.add baddL.neg
  · intro X _ hx
    obtain ⟨b,hb⟩ := fixedAmbient_embedding X (hx.trans hkc)
    refine ⟨(LinearMap.inl ℤ FixedAmbient (RAxis × H UAxis × P)).comp b.toIntLinearMap, ?_⟩
    exact fun _ _ h => hb (congrArg Prod.fst h)
  · exact fun j _ => fixed_endomorphism_family hk hkc hK (n j)

/-- Include also the small cardinal bounds. Every singleton is a rectangle. -/
theorem kunen_countable (A : Type) [Countable A] : Kunen A := by
  let _ : MeasurableSpace (A × A) := MeasurableSpace.generateFrom (Rectangles A)
  have si : MeasurableSingletonClass (A × A) := by
    constructor
    intro p
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨{p.1}, trivial, {p.2}, trivial, Set.singleton_prod_singleton⟩
  exact fun S => (Set.to_countable S).measurableSet

theorem higher_iff_kunen (hkc : #K ≤ Cardinal.continuum) (hj : ∃ j, 2 ≤ n j + 1) :
    Universal K n src out ↔ Kunen K := by
  obtain ⟨j,hj⟩ := hj
  rcases le_total ℵ₀ (#K) with hk | hk
  · exact ⟨kunen_of_universal hk j hj, universal_of_kunen hk hkc⟩
  · have : Countable K := Cardinal.mk_le_aleph0_iff.mp hk
    refine ⟨fun _ => kunen_countable K, fun _ => ?_⟩
    have u : Universal ℕ n src out := universal_of_kunen Cardinal.mk_nat.ge
      (Cardinal.mk_nat.le.trans Cardinal.aleph0_le_continuum) (kunen_countable ℕ)
    obtain ⟨H,h,m,s,a,b,F,f,r⟩ := u
    exact ⟨H,h,m,s,a,b,F,f,fun A t c => @r A t
      (fun i => (c i).trans (hk.trans Cardinal.mk_nat.ge))⟩

/-- Invariants and Universality, §16.2.6, uni:borelcycles.
All bounds are per sort. The input and output maps use a common index set,
with no injectivity, disjointness, or well-foundedness hypothesis. -/
theorem borel_multilinear_operations (K : Type) (hkc : #K ≤ Cardinal.continuum)
    (I J : Type) (_sorts : Countable I) [Countable J]
    (n : J → ℕ) (src : ∀ j, Fin (n j + 1) → I) (out : J → I) :
    ((∃ j, 2 ≤ n j + 1) → (Universal K n src out ↔ Kunen K)) ∧
    ((∀ j, n j + 1 < 2) → Universal K n src out) :=
  ⟨higher_iff_kunen hkc, universal_unary hkc src out⟩

#print axioms universal_of_kunen
#print axioms kunen_countable
#print axioms higher_iff_kunen
#print axioms borel_multilinear_operations
end InvariantsUniversality.BorelCycles
