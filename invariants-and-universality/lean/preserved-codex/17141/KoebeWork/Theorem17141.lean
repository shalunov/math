import KoebeWork.Endpoint
import KoebeWork.DrawConversion

/-! Theorem 17.14.1 for ordinary planar drawings by continuous simple
arcs. Connectedness and a uniform finite degree bound belong to the single
universal host. The conversion applies separately to any ordinary host. -/
namespace PlanarHost
universe u v

/-- Bounded-degree planar hosts, with the topological interpretation of
"planar" in both the existence assertion and the conversion assertion. -/
theorem boundedDegreePlanarHostsTopological (Δ : ℕ) :
    (∃ (W : Type) (J : SimpleGraph W) (D : ℕ), Countable W ∧ J.Connected ∧
      (∀ w, IU.Root.valency J w ≤ D) ∧ DrawInducedClass.{u,0} Δ J) ∧
      DrawConversionClaim.{u,v} Δ := by
  obtain ⟨W,J,D,hw,hc,hb,hi⟩ := (uni_val_planar_bounded.{u,v} Δ).1
  refine ⟨⟨W,J,D,hw,hc,hb,?_⟩,drawConversion Δ⟩
  rintro V _ G ⟨drawing⟩ h
  exact hi G drawing.planar h

end PlanarHost
