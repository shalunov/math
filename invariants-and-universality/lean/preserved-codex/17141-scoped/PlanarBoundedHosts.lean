import IU17141.FiniteHost
import IU17141.Scope

/-! Theorem 17.14.1, Bounded-degree planar hosts. The existence assertion
uses the named finite packing theorem Koebe. The conversion assertion
is proved independently in printedConversion. -/

namespace PlanarHost
universe u v
open SimpleGraph Asymptotics Filter

/-- Conversion from any ordinary host, with an exact bound for the
construction before any optional connection by a new ray. -/
def ConversionClaim (Δ : ℕ) : Prop :=
  (∀ {W : Type v} (H : SimpleGraph W) (D : ℕ),
    (∀ w, IU.Root.valency H w ≤ D) → OrdinaryClass.{u,v} Δ H →
    ∃ (U : Type v) (J : SimpleGraph U),
      (Countable W → Countable U) ∧ InducedClass.{u,v} Δ J ∧
      (∀ z, IU.Root.valency J z ≤ budget D (slots Δ)) ∧
      (∀ z, IU.Root.valency J z ≤ (20 * (1+D)^3 : ℕ)) ∧
      (Δ ≤ 3 → ∀ z, IU.Root.valency J z ≤ (20 * (1+D)^2 : ℕ))) ∧
  ((fun D : ℕ => (budget D (slots Δ) : ℝ)) =O[atTop] (fun D => (1+(D : ℝ))^3)) ∧
  (Δ ≤ 3 → (fun D : ℕ => (budget D (slots Δ) : ℝ)) =O[atTop] (fun D => (1+(D : ℝ))^2))

theorem printedConversion (Δ : ℕ) : ConversionClaim.{u,v} Δ := by
  refine ⟨?_, budget_bigO (fun D => cubic D Δ), fun h => budget_bigO (fun D => quadratic D h)⟩
  intro W H D hb hh
  obtain ⟨bound, induced⟩ := conversion (bounded_iff_valency.mpr hb) hh.toHost
  exact ⟨Mask H (slots Δ), maskGraph H (slots Δ), fun _ => inferInstance, InducedClass.ofHost induced,
    bounded_iff_valency.mp bound, bounded_iff_valency.mp (bound.mono (cubic D Δ)),
    fun h => bounded_iff_valency.mp (bound.mono (quadratic D h))⟩

/-- The complete printed pair of conclusions, conditional only on finite
Koebe for a marked triangulation. Guests and arbitrary ordinary hosts may
belong to different universes. The countable host can be chosen in Type 0. -/
theorem boundedDegreePlanarHosts (koebe : Koebe.{u}) (Δ : ℕ) :
    (∃ (W : Type) (J : SimpleGraph W) (D : ℕ), Countable W ∧ J.Connected ∧
      (∀ w, IU.Root.valency J w ≤ D) ∧ InducedClass.{u,0} Δ J) ∧ ConversionClaim.{u,v} Δ := by
  refine ⟨?_, printedConversion Δ⟩
  obtain ⟨H,D,hb,ho⟩ := ordinaryHost koebe Δ
  obtain ⟨bound,induced⟩ := conversion hb ho
  obtain ⟨J,hc,hj,⟨e⟩⟩ := connect bound
  exact ⟨_,J,_,inferInstance,hc,bounded_iff_valency.mp hj,InducedClass.ofHost (induced.extend e)⟩

end PlanarHost
