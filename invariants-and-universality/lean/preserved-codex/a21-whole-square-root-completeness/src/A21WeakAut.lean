import A21WeakRealCDF

open Set Filter MeasureTheory Function
open scoped ENNReal Topology symmDiff
noncomputable section
namespace A21Weak

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure AEPair (μ : Measure X) where
  f : X → X
  g : X → X
  mf : MeasurePreserving f μ μ
  mg : MeasurePreserving g μ μ
  left : (fun x => g (f x)) =ᵐ[μ] id
  right : (fun x => f (g x)) =ᵐ[μ] id

instance {μ : Measure X} : CoeFun (AEPair μ) (fun _ => X → X) := ⟨AEPair.f⟩

def AEPair.transported {μ : Measure X} {ν : Measure Y} (T : AEPair μ)
    (e : X → Y) (q : Y → X) (he : MeasurePreserving e μ ν)
    (hq : MeasurePreserving q ν μ) (heq : LeftInverse e q)
    (hqe : (fun x => q (e x)) =ᵐ[μ] id) : AEPair ν where
  f := e ∘ T.f ∘ q
  g := e ∘ T.g ∘ q
  mf := he.comp (T.mf.comp hq)
  mg := he.comp (T.mg.comp hq)
  left := by
    have hleft := hq.quasiMeasurePreserving.ae T.left
    have hmiddle := (T.mf.comp hq).quasiMeasurePreserving.ae hqe
    filter_upwards [hleft,hmiddle] with y hy hz
    change T.g (T.f (q y)) = q y at hy
    change q (e (T.f (q y))) = T.f (q y) at hz
    change e (T.g (q (e (T.f (q y))))) = y
    rw [hz,hy,heq]
  right := by
    have hright := hq.quasiMeasurePreserving.ae T.right
    have hmiddle := (T.mg.comp hq).quasiMeasurePreserving.ae hqe
    filter_upwards [hright,hmiddle] with y hy hz
    change T.f (T.g (q y)) = q y at hy
    change q (e (T.g (q y))) = T.g (q y) at hz
    change e (T.f (q (e (T.g (q y))))) = y
    rw [hz,hy,heq]

def aeAutSetoid (μ : Measure X) : Setoid (AEPair μ) where
  r T S := T.f =ᵐ[μ] S.f ∧ T.g =ᵐ[μ] S.g
  iseqv := ⟨fun _ => ⟨Filter.EventuallyEq.rfl,Filter.EventuallyEq.rfl⟩,
    fun h => ⟨h.1.symm,h.2.symm⟩,
    fun h k => ⟨h.1.trans k.1,h.2.trans k.2⟩⟩

abbrev AeAut (μ : Measure X) := Quotient (aeAutSetoid μ)

abbrev MeasEvent (X : Type*) [MeasurableSpace X] := {A : Set X // MeasurableSet A}

theorem preimage_aeEq {μ : Measure X} {f g : X → X} (h : f =ᵐ[μ] g) (A : Set X) :
    (f ⁻¹' A) =ᵐ[μ] (g ⁻¹' A) := by
  filter_upwards [h] with x hx
  change (f x ∈ A) = (g x ∈ A)
  rw [hx]

def aeWeakRead (μ : Measure X) (p : MeasEvent X × MeasEvent X) : AeAut μ → ℝ :=
  Quotient.lift (fun T : AEPair μ => μ.real (p.2.1 ∩ T.f ⁻¹' p.1.1)) (by
    intro T S h
    have he := preimage_aeEq h.1 p.1.1
    have hint : (p.2.1 ∩ T.f ⁻¹' p.1.1) =ᵐ[μ] (p.2.1 ∩ S.f ⁻¹' p.1.1) := by
      filter_upwards [he] with x hx
      change (x ∈ p.2.1 ∧ T.f x ∈ p.1.1) = (x ∈ p.2.1 ∧ S.f x ∈ p.1.1)
      change (T.f x ∈ p.1.1) = (S.f x ∈ p.1.1) at hx
      rw [hx]
    rw [measureReal_def, measureReal_def, measure_congr hint])

@[instance_reducible] def weakTopology (μ : Measure X) : TopologicalSpace (AeAut μ) :=
  TopologicalSpace.induced (fun T (p : MeasEvent X × MeasEvent X) => aeWeakRead μ p T) inferInstance

theorem weak_read_dist_bound {μ : Measure X} [IsFiniteMeasure μ]
    (T S : AEPair μ) (A B : MeasEvent X) :
    dist (μ.real (B.1 ∩ T.f ⁻¹' A.1)) (μ.real (B.1 ∩ S.f ⁻¹' A.1)) ≤
      μ.real ((T.f ⁻¹' A.1) ∆ (S.f ⁻¹' A.1)) := by
  rw [Real.dist_eq]
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    (B.2.inter (T.mf.measurable A.2)).nullMeasurableSet
    (B.2.inter (S.mf.measurable A.2)).nullMeasurableSet).trans (measureReal_mono ?_)
  rw [Set.symmDiff_def,Set.symmDiff_def]
  intro x hx
  rcases hx with ⟨⟨hB,hT⟩, hn⟩ | ⟨⟨hB,hS⟩, hn⟩
  · exact Or.inl ⟨hT,fun hS => hn ⟨hB,hS⟩⟩
  · exact Or.inr ⟨hS,fun hT => hn ⟨hB,hT⟩⟩

theorem continuous_aeAut_of_preimage {Z : Type*} [TopologicalSpace Z]
    {μ : Measure X} [IsFiniteMeasure μ] (F : Z → AEPair μ)
    (h : ∀ z (A : MeasEvent X),
      Tendsto (fun t => μ (((F t).f ⁻¹' A.1) ∆ ((F z).f ⁻¹' A.1))) (𝓝 z) (𝓝 0)) :
    @Continuous Z (AeAut μ) inferInstance (weakTopology μ) (fun z => Quotient.mk _ (F z)) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro p
  apply continuous_iff_continuousAt.2
  intro z
  have hh : Tendsto (fun t => μ.real (((F t).f ⁻¹' p.1.1) ∆ ((F z).f ⁻¹' p.1.1))) (𝓝 z) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h z p.1)
  apply Metric.continuousAt_iff'.2
  intro ε hε
  have hs := hh.eventually (gt_mem_nhds hε)
  filter_upwards [hs] with t ht
  exact (weak_read_dist_bound (F t) (F z) p.1 p.2).trans_lt ht

end A21Weak

