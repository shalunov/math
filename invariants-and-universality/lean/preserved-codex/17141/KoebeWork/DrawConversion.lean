import KoebeWork.RegularBase
import KoebeWork.Topological
import PlanarBoundedHosts

/-! Conversion on the class of countable graphs admitting a drawing by
simple continuous arcs. The input host may be uncountable. -/

namespace PlanarHost
universe u v
open SimpleGraph Asymptotics Filter

/-- Ordinary embeddings preserve all edges. -/
def DrawOrdinaryClass (Δ : ℕ) {W : Type v} (H : SimpleGraph W) : Prop :=
  ∀ {V : Type u} [Countable V] (G : SimpleGraph V), Nonempty (Drawing G) →
    (∀ x, IU.Root.valency G x ≤ Δ) →
    ∃ f : V ↪ W, ∀ x y, G.Adj x y → H.Adj (f x) (f y)

/-- Induced embeddings preserve both edges and nonedges. -/
def DrawInducedClass (Δ : ℕ) {W : Type v} (H : SimpleGraph W) : Prop :=
  ∀ {V : Type u} [Countable V] (G : SimpleGraph V), Nonempty (Drawing G) →
    (∀ x, IU.Root.valency G x ≤ Δ) →
    ∃ f : V ↪ W, ∀ x y, G.Adj x y ↔ H.Adj (f x) (f y)

/-- Exact finite-mask degree estimate and its two asymptotic consequences. -/
def DrawConversionClaim (Δ : ℕ) : Prop :=
  (∀ {W : Type v} (H : SimpleGraph W) (D : ℕ),
    (∀ w, IU.Root.valency H w ≤ D) → DrawOrdinaryClass.{u,v} Δ H →
    ∃ (U : Type v) (J : SimpleGraph U),
      (Countable W → Countable U) ∧ DrawInducedClass.{u,v} Δ J ∧
      (∀ z, IU.Root.valency J z ≤ budget D (slots Δ)) ∧
      (∀ z, IU.Root.valency J z ≤ (20 * (1+D)^3 : ℕ)) ∧
      (Δ ≤ 3 → ∀ z, IU.Root.valency J z ≤ (20 * (1+D)^2 : ℕ))) ∧
  ((fun D : ℕ => (budget D (slots Δ) : ℝ)) =O[atTop] (fun D => (1+(D : ℝ))^3)) ∧
  (Δ ≤ 3 → (fun D : ℕ => (budget D (slots Δ) : ℝ)) =O[atTop] (fun D => (1+(D : ℝ))^2))

/-- Use the supplied ordinary embedding of each guest directly. The plane
map of that guest provides its bounded orientation. -/
theorem drawConversion (Δ : ℕ) :
    DrawConversionClaim.{u,v} Δ := by
  refine ⟨?_, (printedConversion.{u,v} Δ).2⟩
  intro W H D hb hh
  have bound : Bounded (maskGraph H (slots Δ)) (budget D (slots Δ)) :=
    maskBound (bounded_iff_valency.mpr hb)
  refine ⟨Mask H (slots Δ), maskGraph H (slots Δ), fun _ => inferInstance, ?_,
    bounded_iff_valency.mp bound, bounded_iff_valency.mp (bound.mono (cubic D Δ)),
    fun h => bounded_iff_valency.mp (bound.mono (quadratic D h))⟩
  rintro V _ G ⟨drawing⟩ hg
  obtain ⟨f,hf⟩ := hh G ⟨drawing⟩ hg
  have hp : Planar G := drawing.planar
  obtain ⟨e⟩ := maskEmbed f hf (hp.oriented (bounded_iff_valency.mpr hg))
  exact ⟨e.toEmbedding, fun _ _ => e.map_adj_iff.symm⟩

end PlanarHost
