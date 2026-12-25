import PID.Endpoints
import PID.Common
import PID.FractionHull

namespace PIDVariant
universe u

theorem residue_iff (R : Type u) [CommRing R] [IsDomain R] (a : R) :
    (∃ f : Cyc a →ₗ[R] FracQuot R, Function.Injective f) ↔ a ≠ 0 := by
  constructor
  · rintro h rfl
    exact (zero_residue R).2 h
  · intro ha
    obtain ⟨f,hf,_⟩ := exists_residue_embedding R a ha
    exact ⟨f,hf⟩

#check uni_variant
#check variant_minima
#check common_module
#check bounded_decomposition
#check literal_copies
#check fraction_only
#check hull_classification
#print axioms residue_iff
#print axioms uni_variant
#print axioms variant_minima
end PIDVariant
