module
public import CycleIteration
public import FixedAmbientDivisibleExact

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Cardinal LevelDivision.Code LevelDivision
open BorelTensors
variable {I J K : Type} [Countable J] {n : J → ℕ}

/-- §16.2.6, the whole unary case, including the empty signature.
No rectangle hypothesis and no lower cardinal bound are used. -/
theorem universal_unary (hkc : #K ≤ Cardinal.continuum)
    (src : ∀ j, Fin (n j + 1) → I) (out : J → I) (hu : ∀ j, n j + 1 < 2) :
    Universal K n src out := by
  let _ := fixedAmbient_standardBorel
  apply sorted_iteration fixedAmbient_add fixedAmbient_neg
  · intro X _ hx
    obtain ⟨b,hb⟩ := fixedAmbient_embedding X (hx.trans hkc)
    exact ⟨b.toIntLinearMap,hb⟩
  · intro j hj
    have := hu j
    omega

#print axioms universal_unary
end InvariantsUniversality.BorelCycles
