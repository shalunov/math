import IU254BorelCCC
import IU254FailureColors

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

variable {X Y D ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {J : X → Set (Set Y)} {x : X} {W : Set ((X × Y) × Witness)}
  {cols : D → ι → X} {S : Fin n → Finset ι} {U : Fin n → Set Y}
  {p : Fin n → ι → Word} {a : Ordinal.{0}} {g : (ℕ → Bool) → D}

abbrev Shift := ℕ → Bool

/-- Both singleton conditions and the unique first failure hold on a
residual set of pairs under the putative meagerness assumption.
This is the pair relation to which the perfect set argument applies. -/
theorem residual_colored_failures
    (hind : ∀ᶠ t in residual Shift, ∀ j, patch W cols S U p a j (g t) ∉ J x)
    (hmeagre : IsMeagre {q : Shift × Shift | ∀ j, patch W cols S U p a j (g q.1) ∩
        patch W cols S U p a j (g q.2) ∉ J x}) :
    ∀ᶠ q in residual (Shift × Shift),
      (∀ j, patch W cols S U p a j (g q.1) ∉ J x) ∧
      (∀ j, patch W cols S U p a j (g q.2) ∉ J x) ∧
      ∃! j, q ∈ firstFailure J x W cols S U p a g j := by
  have hl : Tendsto Prod.fst (residual (Shift × Shift)) (residual Shift) :=
    tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst
  have hr : Tendsto Prod.snd (residual (Shift × Shift)) (residual Shift) :=
    tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd
  filter_upwards [hl.eventually hind,hr.eventually hind,hmeagre] with q hq hq' hbad
  refine ⟨hq,hq',exists_firstFailure ?_⟩
  by_contra hn
  exact hbad (fun j hj => hn ⟨j,hj⟩)

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace D]

/-- No Cantor-indexed family of individually positive shifts can
have a common first failure on every distinct pair of indices. -/
theorem no_homogeneous_failure (hJ : SigmaIdealField J) (hccc : BorelCCC J x)
    (hcols : ∀ i, Measurable (fun d => cols d i)) (hU : ∀ j, MeasurableSet (U j))
    (ha : (Iio a).Countable) (f : Shift → Shift)
    (hp : ∀ t j, patch W cols S U p a j (g (f t)) ∉ J x) :
    ¬ ∃ j, ∀ t u, t ≠ u → (f t,f u) ∈ firstFailure J x W cols S U p a g j := by
  rintro ⟨j,hj⟩
  have hm (t : Shift) : MeasurableSet (patch W cols S U p a j (g (f t))) :=
    (measurableSet_patch_graph W S p hcols hU a ha j).preimage
      (measurable_const.prodMk measurable_id)
  obtain ⟨t,u,hne,hgood⟩ := hccc.cantor_positive_intersection hJ _ hm (fun t => hp t j)
  exact hgood (hj t u hne).1

#print axioms residual_colored_failures
#print axioms no_homogeneous_failure

end InvariantsUniversality.LeastSupports.IdealField
