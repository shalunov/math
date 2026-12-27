import A21WeakAut

open Set Filter MeasureTheory Function
open scoped ENNReal Topology symmDiff
noncomputable section
namespace A21Weak

variable {X Z : Type*} [MeasurableSpace X]

theorem measurable_skew (p : Fin 4 → Fin 4) {f : Fin 4 → X → X}
    (hf : ∀ i, Measurable (f i)) : Measurable (skew p f) := by
  apply measurable_from_prod_countable_right
  intro i
  exact (show Measurable (fun x => (p i, f i x)) from measurable_const.prodMk (hf i))

theorem preserves_skew (μ : Measure X) (p : Equiv.Perm (Fin 4))
    {f : Fin 4 → X → X} (hf : ∀ i, MeasurePreserving (f i) μ μ) :
    MeasurePreserving (skew p f) (law μ) (law μ) := by
  have hm := measurable_skew p (fun i => (hf i).measurable)
  refine ⟨hm, Measure.ext (fun A hA => ?_)⟩
  rw [Measure.map_apply hm hA,tag_eval μ (hm hA),tag_eval μ hA]
  have hrow (i : Fin 4) : μ (slice (skew p f ⁻¹' A) i) = μ (slice A (p i)) := by
    change μ (f i ⁻¹' slice A (p i)) = _
    exact (hf i).measure_preimage ((measurable_const.prodMk measurable_id :
      Measurable (liftTag (p i))) hA).nullMeasurableSet
  simp_rw [hrow]
  exact p.tsum_eq (fun i => (4 : ℝ≥0∞)⁻¹ * μ (slice A i))

def tagAuto (μ : Measure X) (p : Equiv.Perm (Fin 4))
    (f : Fin 4 → X ≃ X)
    (hf : ∀ i, MeasurePreserving (f i) μ μ)
    (hg : ∀ i, MeasurePreserving (f i).symm μ μ) : AEPair (law μ) where
  f := skew p (fun i => f i)
  g := skew p.symm (fun j => (f (p.symm j)).symm)
  mf := preserves_skew μ p hf
  mg := preserves_skew μ p.symm (fun j => hg (p.symm j))
  left := ae_of_all _ (by rintro ⟨i,x⟩; simp [skew])
  right := ae_of_all _ (by rintro ⟨i,x⟩; simp [skew])

theorem transported_tag_map_continuous [TopologicalSpace Z]
    {μ : Measure X} [IsProbabilityMeasure μ] (p : Equiv.Perm (Fin 4))
    (f : Z → Fin 4 → X ≃ X)
    (hf : ∀ z i, MeasurePreserving (f z i) μ μ)
    (hg : ∀ z i, MeasurePreserving (f z i).symm μ μ)
    (hs : ∀ z j (A : MeasEvent X),
      Tendsto (fun t => μ (((f t j) ⁻¹' A.1) ∆ ((f z j) ⁻¹' A.1))) (𝓝 z) (𝓝 0))
    (e : (Fin 4 × X) → UnitI) (q : UnitI → Fin 4 × X)
    (he : MeasurePreserving e (law μ) intervalVol) (hq : MeasurePreserving q intervalVol (law μ))
    (heq : LeftInverse e q) (hqe : (fun x => q (e x)) =ᵐ[law μ] id) :
    @Continuous Z (AeAut intervalVol) inferInstance (weakTopology intervalVol)
      (fun z => Quotient.mk _ ((tagAuto μ p (f z) (hf z) (hg z)).transported e q he hq heq hqe)) := by
  apply continuous_aeAut_of_preimage
  intro z A
  let H := fun w => skew p (fun i => f w i)
  have hm (w : Z) : Measurable (H w) :=
    measurable_skew p (fun i => (hf w i).measurable)
  change Tendsto (fun t => intervalVol
    (((e ∘ H t ∘ q) ⁻¹' A.1) ∆ ((e ∘ H z ∘ q) ⁻¹' A.1))) (𝓝 z) (𝓝 0)
  simp_rw [fun t => transport_error he hq (hm t) (hm z) A.2]
  exact tendsto_tag_error p hm (hm z) (fun j B hB => hs z j ⟨B,hB⟩) (he.measurable A.2)

end A21Weak

