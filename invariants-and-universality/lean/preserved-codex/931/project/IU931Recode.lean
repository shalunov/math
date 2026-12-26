import IU931Finite
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Change the universe of a countable Borel target without changing its classes. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory

universe u v w

theorem recode_ec {X : Type u} [MeasurableSpace X] {E : Setoid X}
    (h : EC.{u,w} E) : EC.{u,v} E := by
  obtain ⟨Z, mZ, sZ, R, f, d, hc⟩ := h
  obtain ⟨r, hr⟩ := exists_measurableEmbedding_real Z
  let : PolishSpace (ULift.{v} ℝ) :=
    (Homeomorph.ulift : ULift.{v} ℝ ≃ₜ ℝ).isClosedEmbedding.polishSpace
  let e : ℝ ≃ᵐ ULift.{v} ℝ := MeasurableEquiv.ulift.symm
  have emb := e.measurableEmbedding.comp hr
  let T := range (e ∘ r)
  let b : Z ≃ᵐ T := emb.equivRange
  refine ⟨T, inferInstance, emb.measurableSet_range.standardBorel, Setoid.comap b.symm R, b ∘ f,
    ⟨d.source, d.target.preimage (b.symm.measurable.prodMap b.symm.measurable),
      b.measurable.comp d.borel, ?_⟩, fun t => (hc (b.symm t)).preimage b.symm.injective⟩
  intro x y
  change E x y ↔ R (b.symm (b (f x))) (b.symm (b (f y)))
  rw [b.symm_apply_apply, b.symm_apply_apply]
  exact d.rel x y

end InvariantsUniversality.ProductsAndOrbit931
