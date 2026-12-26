import KoebeWork.Koebe
import PlanarBoundedHosts

namespace PlanarHost
universe u v

/-- Theorem 17.14.1 with the original finite plane-map predicate. -/
theorem uni_val_planar_bounded (Δ : ℕ) :
    (∃ (W : Type) (J : SimpleGraph W) (D : ℕ), Countable W ∧ J.Connected ∧
      (∀ w, IU.Root.valency J w ≤ D) ∧ InducedClass.{u,0} Δ J) ∧ ConversionClaim.{u,v} Δ :=
  boundedDegreePlanarHosts koebe Δ

end PlanarHost
