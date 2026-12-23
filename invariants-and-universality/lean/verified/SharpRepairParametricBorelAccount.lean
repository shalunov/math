module
public import SharpRepairPhysicalAccount
import all SharpRepairPhysicalAccount
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Probability.Kernel.Disintegration.Unique
public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InvariantsUniversality.Transport.SharpRepair

variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]

/-- Pointwise finite positive subtraction is a jointly measurable
operation on Borel families, provided the entire subbudget fits. -/
noncomputable def physicalKernelSub (κ η : Kernel A Z) [IsFiniteKernel η] (h : η ≤ κ) :
    Kernel A Z :=
  ⟨fun a => κ a - η a,
    Measure.measurable_of_measurable_coe _ (fun s hs => by
      simp_rw [Measure.sub_apply hs (h _)]
      exact (κ.measurable_coe hs).sub (η.measurable_coe hs))⟩

theorem physicalKernelSub_apply (κ η : Kernel A Z) [IsFiniteKernel η] (h : η ≤ κ) (a : A) :
    physicalKernelSub κ η h a = κ a - η a := by
  simp only [physicalKernelSub,Kernel.coe_mk]

/-- Borel dependence of density multiplication even when the density
reads both the experiment parameter and the physical mark. -/
noncomputable def physicalKernelDensity (κ : Kernel A Z) [IsSFiniteKernel κ]
    (f : A × Z → ℝ≥0∞) (hf : Measurable f) : Kernel A Z :=
  ⟨fun a => (κ a).withDensity (fun z => f (a,z)),
    Measure.measurable_of_measurable_coe _ (fun s hs => by
      simp_rw [withDensity_apply _ hs]
      exact Measurable.setLIntegral_kernel_prod_right (κ := κ)
        (f := fun a z => f (a,z)) hf hs)⟩

theorem physicalKernelDensity_apply (κ : Kernel A Z) [IsSFiniteKernel κ] (f : A × Z → ℝ≥0∞)
    (hf : Measurable f) (a : A) :
    physicalKernelDensity κ f hf a = (κ a).withDensity (fun z => f (a,z)) := by
  simp only [physicalKernelDensity,Kernel.coe_mk]

#print axioms physicalKernelSub
#print axioms physicalKernelDensity

/-- The lattice overlap is the pointwise minimum of two densities on
a common law, without extending countably additive measures to charges. -/
theorem physical_density_inf (ρ : Measure Z) {f g : Z → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ρ.withDensity (fun z => min (f z) (g z)) =
      ρ.withDensity f ⊓ ρ.withDensity g := by
  let j := ρ.withDensity fun z => min (f z) (g z)
  change j = _
  apply le_antisymm
  · apply le_inf
    · apply Measure.le_iff.mpr
      intro s hs
      rw [show j = ρ.withDensity (fun z => min (f z) (g z)) from rfl,
        withDensity_apply _ hs,withDensity_apply _ hs]
      exact lintegral_mono (fun z => min_le_left _ _)
    · apply Measure.le_iff.mpr
      intro s hs
      rw [show j = ρ.withDensity (fun z => min (f z) (g z)) from rfl,
        withDensity_apply _ hs,withDensity_apply _ hs]
      exact lintegral_mono (fun z => min_le_right _ _)
  · apply Measure.le_iff.mpr
    intro s hs
    let t := {z | f z ≤ g z}
    have ht : MeasurableSet t := measurableSet_le hf hg
    have hd : Disjoint (t ∩ s) (tᶜ ∩ s) := by
      rw [Set.disjoint_left]
      exact fun _ hz hu => hu.1 hz.1
    have hu : (t ∩ s) ∪ (tᶜ ∩ s) = s := by
      rw [← union_inter_distrib_right,union_compl_self,univ_inter]
    have hL : j (t ∩ s) = (ρ.withDensity f) (t ∩ s) := by
      rw [show j = ρ.withDensity (fun z => min (f z) (g z)) from rfl,
        withDensity_apply _ (ht.inter hs),withDensity_apply _ (ht.inter hs)]
      exact lintegral_congr_ae ((ae_restrict_mem (ht.inter hs)).mono fun _ h => min_eq_left h.1)
    have hR : j (tᶜ ∩ s) = (ρ.withDensity g) (tᶜ ∩ s) := by
      rw [show j = ρ.withDensity (fun z => min (f z) (g z)) from rfl,
        withDensity_apply _ (ht.compl.inter hs),withDensity_apply _ (ht.compl.inter hs)]
      exact lintegral_congr_ae ((ae_restrict_mem (ht.compl.inter hs)).mono fun _ h => min_eq_right (le_of_not_ge h.1))
    rw [Measure.inf_apply hs]
    calc
      _ ≤ (ρ.withDensity f) (t ∩ s) + (ρ.withDensity g) (tᶜ ∩ s) := by
        apply sInf_le
        exact ⟨t,rfl⟩
      _ = j (t ∩ s) + j (tᶜ ∩ s) := by rw [hL,hR]
      _ = j s := (measure_union hd (ht.compl.inter hs)).symm.trans (congrArg j hu)

#print axioms physical_density_inf

section ParametricOverlap

private noncomputable def taggedPositiveBank (κ η : Kernel A Z) : Kernel A (Z × Bool) :=
  κ.map (fun z => (z,false)) + η.map (fun z => (z,true))

private theorem taggedPositiveBank_left (κ η : Kernel A Z) (a : A)
    (s : Set Z) (hs : MeasurableSet s) :
    (taggedPositiveBank κ η a) (s ×ˢ {false}) = κ a s := by
  have h₁ : (fun z : Z => (z,false)) ⁻¹' (s ×ˢ {false}) = s := by ext z; simp
  have h₂ : (fun z : Z => (z,true)) ⁻¹' (s ×ˢ {false}) = ∅ := by ext z; simp
  rw [taggedPositiveBank,add_apply,Measure.add_apply,
    Kernel.map_apply (f := fun z : Z => (z,false)) κ (measurable_id.prodMk measurable_const),
    Kernel.map_apply (f := fun z : Z => (z,true)) η (measurable_id.prodMk measurable_const),
    Measure.map_apply (f := fun z : Z => (z,false)) (measurable_id.prodMk measurable_const)
      (hs.prod (measurableSet_singleton _)),
    Measure.map_apply (f := fun z : Z => (z,true)) (measurable_id.prodMk measurable_const)
      (hs.prod (measurableSet_singleton _)),h₁,h₂,measure_empty,add_zero]

private theorem taggedPositiveBank_right (κ η : Kernel A Z) (a : A)
    (s : Set Z) (hs : MeasurableSet s) :
    (taggedPositiveBank κ η a) (s ×ˢ {true}) = η a s := by
  have h₁ : (fun z : Z => (z,false)) ⁻¹' (s ×ˢ {true}) = ∅ := by ext z; simp
  have h₂ : (fun z : Z => (z,true)) ⁻¹' (s ×ˢ {true}) = s := by ext z; simp
  rw [taggedPositiveBank,add_apply,Measure.add_apply,
    Kernel.map_apply (f := fun z : Z => (z,false)) κ (measurable_id.prodMk measurable_const),
    Kernel.map_apply (f := fun z : Z => (z,true)) η (measurable_id.prodMk measurable_const),
    Measure.map_apply (f := fun z : Z => (z,false)) (measurable_id.prodMk measurable_const)
      (hs.prod (measurableSet_singleton _)),
    Measure.map_apply (f := fun z : Z => (z,true)) (measurable_id.prodMk measurable_const)
      (hs.prod (measurableSet_singleton _)),h₁,h₂,measure_empty,zero_add]

private instance taggedPositiveBankFinite (κ η : Kernel A Z) [IsFiniteKernel κ] [IsFiniteKernel η] :
    IsFiniteKernel (taggedPositiveBank κ η) := by
  unfold taggedPositiveBank
  infer_instance

variable [MeasurableSpace.CountableOrCountablyGenerated A Z]

private theorem condTaggedDensityLeft (κ η : Kernel A Z) [IsFiniteKernel κ] [IsFiniteKernel η] (a : A) :
    ((taggedPositiveBank κ η).fst a).withDensity
      (fun z => ((taggedPositiveBank κ η).condKernel (a,z)) {false}) = κ a := by
  ext s hs
  rw [withDensity_apply _ hs]
  have h := Kernel.compProd_apply_prod (κ := (taggedPositiveBank κ η).fst)
    (η := (taggedPositiveBank κ η).condKernel) (a:=a) hs (measurableSet_singleton false)
  rw [Kernel.disintegrate _ _,taggedPositiveBank_left κ η a s hs] at h
  exact h.symm

private theorem condTaggedDensityRight (κ η : Kernel A Z) [IsFiniteKernel κ] [IsFiniteKernel η] (a : A) :
    ((taggedPositiveBank κ η).fst a).withDensity
      (fun z => ((taggedPositiveBank κ η).condKernel (a,z)) {true}) = η a := by
  ext s hs
  rw [withDensity_apply _ hs]
  have h := Kernel.compProd_apply_prod (κ := (taggedPositiveBank κ η).fst)
    (η := (taggedPositiveBank κ η).condKernel) (a:=a) hs (measurableSet_singleton true)
  rw [Kernel.disintegrate _ _,taggedPositiveBank_right κ η a s hs] at h
  exact h.symm

/-- One Borel kernel has precisely the pointwise lattice overlap, even
though the formula for the measure infimum uses an uncountable family
of cuts. Conditional Boolean tagging furnishes the two densities. -/
noncomputable def physicalKernelInf (κ η : Kernel A Z) [IsFiniteKernel κ] [IsFiniteKernel η] :
    Kernel A Z :=
  physicalKernelDensity (taggedPositiveBank κ η).fst
    (fun q => min (((taggedPositiveBank κ η).condKernel q) {false})
                  (((taggedPositiveBank κ η).condKernel q) {true}))
    (((taggedPositiveBank κ η).condKernel.measurable_coe (measurableSet_singleton false)).min
      ((taggedPositiveBank κ η).condKernel.measurable_coe (measurableSet_singleton true)))

theorem physicalKernelInf_apply (κ η : Kernel A Z) [IsFiniteKernel κ] [IsFiniteKernel η] (a : A) :
    physicalKernelInf κ η a = κ a ⊓ η a := by
  unfold physicalKernelInf
  rw [physicalKernelDensity_apply,physical_density_inf,
    condTaggedDensityLeft,condTaggedDensityRight]
  · exact ((taggedPositiveBank κ η).condKernel.measurable_coe
      (measurableSet_singleton false)).comp measurable_prodMk_left
  · exact ((taggedPositiveBank κ η).condKernel.measurable_coe
      (measurableSet_singleton true)).comp measurable_prodMk_left

end ParametricOverlap

#print axioms physicalKernelInf_apply

private theorem taggedPositiveBank_fst (κ η : Kernel A Z) (a : A) :
    (taggedPositiveBank κ η).fst a = κ a + η a := by
  have h₁ : Measurable (fun z : Z => (z,false)) := measurable_id.prodMk measurable_const
  have h₂ : Measurable (fun z : Z => (z,true)) := measurable_id.prodMk measurable_const
  rw [Kernel.fst_apply,taggedPositiveBank,add_apply,Measure.map_add _ _ measurable_fst,
    Kernel.map_apply κ h₁,Kernel.map_apply η h₂,Measure.map_map measurable_fst h₁,
    Measure.map_map measurable_fst h₂]
  exact congrArg₂ (·+·) (Measure.map_id) (Measure.map_id)

instance physicalKernelSubFinite (κ η : Kernel A Z) [IsFiniteKernel κ]
    [IsFiniteKernel η] (h : η ≤ κ) : IsFiniteKernel (physicalKernelSub κ η h) :=
  isFiniteKernel_of_le (κ := physicalKernelSub κ η h) (ν := κ) (fun a => by
    simpa only [physicalKernelSub_apply] using (Measure.sub_le : κ a - η a ≤ κ a))

section ParametricAcceptance

variable [MeasurableSpace.CountableOrCountablyGenerated A Z]

/-- A measurable, everywhere bounded version of the exact retention
density on every fibre, not an identity only under one prior on A. -/
theorem physical_kernel_acceptance (κ η : Kernel A Z) [IsFiniteKernel κ] [IsFiniteKernel η]
    (h : η ≤ κ) :
    ∃ f : A × Z → ℝ≥0∞, Measurable f ∧
      (∀ a z, f (a,z) ≤ 1) ∧
      ∀ a, (κ a).withDensity (fun z => f (a,z)) = η a := by
  let U := physicalKernelSub κ η h
  let G := taggedPositiveBank η U
  let f (p : A × Z) := G.condKernel p {false}
  have hB (a : A) : G.fst a = κ a := by
    rw [show G = taggedPositiveBank η U from rfl,taggedPositiveBank_fst]
    unfold U
    rw [physicalKernelSub_apply,add_comm]
    exact Measure.sub_add_cancel_of_le (h a)
  refine ⟨f,G.condKernel.measurable_coe (measurableSet_singleton false),?_,?_⟩
  · intro a z
    change G.condKernel (a,z) {false} ≤ 1
    calc
      _ ≤ G.condKernel (a,z) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  · intro a
    change (κ a).withDensity (fun z => G.condKernel (a,z) {false}) = η a
    rw [← hB a]
    exact condTaggedDensityLeft η U a

end ParametricAcceptance

#print axioms physical_kernel_acceptance

theorem physicalKernelDensity_le_bounded (κ : Kernel A Z) [IsSFiniteKernel κ]
    (f : A × Z → ℝ≥0∞) (hf : Measurable f) (h : ∀ p, f p ≤ 1) :
    physicalKernelDensity κ f hf ≤ κ := by
  intro a
  rw [physicalKernelDensity_apply]
  exact withDensity_le_self_of_bounded _ _ (fun z => h (a,z))

theorem physicalKernelDensityFinite (κ : Kernel A Z) [IsFiniteKernel κ]
    (f : A × Z → ℝ≥0∞) (hf : Measurable f) (h : ∀ p, f p ≤ 1) :
    IsFiniteKernel (physicalKernelDensity κ f hf) :=
  isFiniteKernel_of_le (physicalKernelDensity_le_bounded κ f hf h)

private noncomputable def kernelTracePush (K : Kernel (A × Z) Z) (n : ℕ)
    (L : Kernel A (TraceHistory Z n)) : Kernel A (TraceHistory Z (n+1)) :=
  L ⊗ₖ K.comap (fun p => (p.1,traceLast n p.2))
    (measurable_fst.prodMk ((measurable_traceLast n).comp measurable_snd))

private instance kernelTracePushFinite (K : Kernel (A × Z) Z) [IsMarkovKernel K]
    (n : ℕ) (L : Kernel A (TraceHistory Z n)) [IsFiniteKernel L] :
    IsFiniteKernel (kernelTracePush K n L) := by
  let K' := K.comap (fun p : A × TraceHistory Z n => (p.1,traceLast n p.2))
    (measurable_fst.prodMk ((measurable_traceLast n).comp measurable_snd))
  change IsFiniteKernel (L ⊗ₖ K')
  infer_instance

private theorem kernelTracePush_apply (K : Kernel (A × Z) Z) [IsMarkovKernel K]
    (n : ℕ) (L : Kernel A (TraceHistory Z n)) [IsFiniteKernel L] (a : A) :
    kernelTracePush K n L a = (L a) ⊗ₘ K.comap (fun w : TraceHistory Z n => (a,traceLast n w))
      (measurable_const.prodMk (measurable_traceLast n)) := by
  let K' := K.comap (fun p : A × TraceHistory Z n => (p.1,traceLast n p.2))
    (measurable_fst.prodMk ((measurable_traceLast n).comp measurable_snd))
  have he : (L ⊗ₖ K') a = (L a) ⊗ₘ K.comap
      (fun w : TraceHistory Z n => (a,traceLast n w)) (measurable_const.prodMk (measurable_traceLast n)) := by
    ext s hs
    rw [Kernel.compProd_apply hs,Measure.compProd_apply hs]
    simp_rw [K',Kernel.comap_apply]
  exact he

noncomputable def physicalLiveTraceKernel (K : Kernel (A × Z) Z) [IsMarkovKernel K]
    (f : A × Z → ℝ≥0∞) (hf : Measurable f) (hBound : ∀ p, f p ≤ 1)
    (μ : Kernel A Z) [hμ : IsFiniteKernel μ] :
    (n : ℕ) → {M : Kernel A (TraceHistory Z n) // IsFiniteKernel M}
  | 0 => ⟨μ,hμ⟩
  | n+1 =>
    let L := physicalLiveTraceKernel K f hf hBound μ n
    let _ : IsFiniteKernel L.1 := L.2
    let H := kernelTracePush K n L.1
    let z (p : A × TraceHistory Z (n+1)) := f (p.1,traceLast (n+1) p.2)
    have hz : Measurable z :=
      hf.comp (measurable_fst.prodMk ((measurable_traceLast (n+1)).comp measurable_snd))
    ⟨physicalKernelDensity H z hz,physicalKernelDensityFinite H z hz (fun p => hBound (p.1,traceLast (n+1) p.2))⟩

noncomputable def physicalExitTraceKernel (K : Kernel (A × Z) Z) [IsMarkovKernel K]
    (f : A × Z → ℝ≥0∞) (hf : Measurable f) (hBound : ∀ p, f p ≤ 1)
    (μ : Kernel A Z) [IsFiniteKernel μ] (n : ℕ) : Kernel A (TraceHistory Z (n+1)) :=
  let L := physicalLiveTraceKernel K f hf hBound μ n
  let _ : IsFiniteKernel L.1 := L.2
  let H := kernelTracePush K n L.1
  physicalKernelDensity H (fun p => 1-f (p.1,traceLast (n+1) p.2))
    (measurable_const.sub (hf.comp
      (measurable_fst.prodMk ((measurable_traceLast (n+1)).comp measurable_snd))))

theorem physicalLiveTraceKernel_zero (K : Kernel (A × Z) Z) [IsMarkovKernel K]
    (f : A × Z → ℝ≥0∞) (hf : Measurable f) (hBound : ∀ p, f p ≤ 1)
    (μ : Kernel A Z) [IsFiniteKernel μ] : (physicalLiveTraceKernel K f hf hBound μ 0).1 = μ := by
  rw [physicalLiveTraceKernel]

theorem physicalLiveTraceKernel_succ (K : Kernel (A × Z) Z) [IsMarkovKernel K]
    (f : A × Z → ℝ≥0∞) (hf : Measurable f) (hBound : ∀ p, f p ≤ 1)
    (μ : Kernel A Z) [IsFiniteKernel μ] (n : ℕ) (a : A) :
    (physicalLiveTraceKernel K f hf hBound μ (n+1)).1 a =
      (((physicalLiveTraceKernel K f hf hBound μ n).1 a) ⊗ₘ
        K.comap (fun w : TraceHistory Z n => (a,traceLast n w))
          (measurable_const.prodMk (measurable_traceLast n))).withDensity
        (fun w => f (a,traceLast (n+1) w)) := by
  let _ := (physicalLiveTraceKernel K f hf hBound μ n).2
  rw [physicalLiveTraceKernel,physicalKernelDensity_apply,kernelTracePush_apply]
  rfl

theorem physicalExitTraceKernel_apply (K : Kernel (A × Z) Z) [IsMarkovKernel K]
    (f : A × Z → ℝ≥0∞) (hf : Measurable f) (hBound : ∀ p, f p ≤ 1)
    (μ : Kernel A Z) [IsFiniteKernel μ] (n : ℕ) (a : A) :
    physicalExitTraceKernel K f hf hBound μ n a =
      (((physicalLiveTraceKernel K f hf hBound μ n).1 a) ⊗ₘ
        K.comap (fun w : TraceHistory Z n => (a,traceLast n w))
          (measurable_const.prodMk (measurable_traceLast n))).withDensity
        (fun w => 1-f (a,traceLast (n+1) w)) := by
  let _ := (physicalLiveTraceKernel K f hf hBound μ n).2
  rw [physicalExitTraceKernel,physicalKernelDensity_apply,kernelTracePush_apply]
  rfl

#print axioms physicalLiveTraceKernel_succ
#print axioms physicalExitTraceKernel_apply

section DirectedInputIdentification
variable [StandardBorelSpace Z] [Nonempty Z]
variable [MeasurableSpace.CountableOrCountablyGenerated A Z]

theorem physical_parametric_directed_inputs (Γ : Kernel A (Z × Z)) [IsFiniteKernel Γ] :
    ∃ b : Kernel A Z, ∃ (_ : IsFiniteKernel b),
      ∃ h : A × Z → ℝ≥0∞, Measurable h ∧ (∀ p, h p ≤ 1) ∧
      ∀ a, b a = (Γ a).fst - directedCommon (Γ a) ∧
        (fun z => Γ.condKernel (a,z)) =ᵐ[(Γ a).fst] (Γ a).condKernel ∧
        (fun z => h (a,z)) =ᵐ[(Γ a).snd] directedAcceptance (Γ a) := by
  let C := physicalKernelInf Γ.fst Γ.snd
  have hC₁ : C ≤ Γ.fst := fun a => by rw [show C a = _ from physicalKernelInf_apply _ _ a]; exact inf_le_left
  have hC₂ : C ≤ Γ.snd := fun a => by rw [show C a = _ from physicalKernelInf_apply _ _ a]; exact inf_le_right
  let _ : IsFiniteKernel C := isFiniteKernel_of_le hC₁
  let b := physicalKernelSub Γ.fst C hC₁
  obtain ⟨h,hm,hLe,hLaw⟩ := physical_kernel_acceptance Γ.snd C hC₂
  have hC (a : A) : C a = directedCommon (Γ a) := by
    unfold C directedCommon
    rw [physicalKernelInf_apply,Kernel.fst_apply,Kernel.snd_apply]
    rfl
  refine ⟨b,by unfold b; infer_instance,h,hm,(fun p => hLe p.1 p.2),fun a => ?_⟩
  refine ⟨?_,?_,?_⟩
  · rw [show b a = _ from physicalKernelSub_apply _ _ _ _,Kernel.fst_apply,hC]
    rfl
  · have he := Γ.condKernel_apply_eq_condKernel a
    rw [Kernel.fst_apply] at he
    exact he
  · have he := hLaw a
    rw [Kernel.snd_apply,hC] at he
    have hFixed : (Γ a).snd.withDensity (directedAcceptance (Γ a)) = directedCommon (Γ a) := by
      have hFixed' := directed_keep_reference (Γ a)
      unfold keepArrival at hFixed'
      have hh : (Γ a).condKernel ∘ₘ (Γ a).fst = (Γ a).snd := by
        rw [← Measure.snd_compProd,(Γ a).disintegrate (Γ a).condKernel]
      rw [hh] at hFixed'
      exact hFixed'
    have hslice : Measurable (fun z => h (a,z)) := hm.comp measurable_prodMk_left
    exact (withDensity_eq_iff_of_sigmaFinite hslice.aemeasurable
      (directedAcceptance_measurable (Γ a)).aemeasurable).mp (he.trans hFixed.symm)

end DirectedInputIdentification

#print axioms physical_parametric_directed_inputs

section FixedTraceIdentification

variable [StandardBorelSpace Z] [Nonempty Z]

private theorem directedLive_last_le (γ : Measure (Z × Z)) [IsFiniteMeasure γ] (n : ℕ) :
    (traceLive γ.condKernel (directedAcceptance γ) (γ.fst-directedCommon γ) n).map
      (traceLast n) ≤ γ.fst := by
  rw [traceLive_last γ.condKernel (directedAcceptance γ)
    (directedAcceptance_measurable γ) (directedAcceptance_le_one γ)]
  exact (Measure.le_sum _ n).trans (directed_visits_occupation γ).1

private theorem physical_traceAdvance_congr (γ : Measure (Z × Z)) [IsFiniteMeasure γ]
    (K : Kernel Z Z) [IsMarkovKernel K] (hK : K =ᵐ[γ.fst] γ.condKernel)
    (n : ℕ) (L : Measure (TraceHistory Z n)) (hL : L.map (traceLast n) ≤ γ.fst) :
    traceAdvance K n L = traceAdvance γ.condKernel n L := by
  unfold traceAdvance
  apply Measure.compProd_congr
  have he := ae_of_ae_map (measurable_traceLast n).aemeasurable (ae_mono hL hK)
  filter_upwards [he] with z hz
  simp only [Kernel.comap_apply]
  exact hz

private theorem physical_traceAdvance_last_le (γ : Measure (Z × Z)) [IsFiniteMeasure γ]
    (n : ℕ) (L : Measure (TraceHistory Z n)) [IsFiniteMeasure L]
    (hL : L.map (traceLast n) ≤ γ.fst) :
    (traceAdvance γ.condKernel n L).map (traceLast (n+1)) ≤ γ.snd := by
  let K := γ.condKernel.comap (traceLast n) (measurable_traceLast n)
  unfold traceAdvance
  change (L ⊗ₘ K).snd ≤ γ.snd
  have he : γ.condKernel ∘ₘ (L.map (traceLast n)) = K ∘ₘ L :=
    Measure.bind_map (measurable_traceLast n).aemeasurable γ.condKernel.aemeasurable
  rw [Measure.snd_compProd,← he]
  have hh : γ.condKernel ∘ₘ γ.fst = γ.snd := by
    rw [← Measure.snd_compProd,γ.disintegrate γ.condKernel]
  rw [← hh]
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.bind_apply hs γ.condKernel.aemeasurable,Measure.bind_apply hs γ.condKernel.aemeasurable]
  exact lintegral_mono' hL le_rfl

/-- Up to the exact controlling laws, the Borel joint disintegration
does not change a single physical live or exiting history law. -/
theorem physical_trace_live_exit_congr (γ : Measure (Z × Z)) [IsFiniteMeasure γ]
    (K : Kernel Z Z) [IsMarkovKernel K] (hK : K =ᵐ[γ.fst] γ.condKernel)
    (h : Z → ℝ≥0∞) (hh : h =ᵐ[γ.snd] directedAcceptance γ) (n : ℕ) :
    let B := γ.fst - directedCommon γ
    (traceLive K h B n = traceLive γ.condKernel (directedAcceptance γ) B n) ∧
      traceExit K h B n = traceExit γ.condKernel (directedAcceptance γ) B n := by
  intro B
  let L (k : ℕ) := traceLive γ.condKernel (directedAcceptance γ) B k
  have hL (k : ℕ) : (L k).map (traceLast k) ≤ γ.fst := directedLive_last_le γ k
  have hLF (k : ℕ) : IsFiniteMeasure (L k) := by
    constructor
    have ht := hL k univ
    rw [Measure.map_apply (measurable_traceLast k) MeasurableSet.univ,preimage_univ] at ht
    exact ht.trans_lt (measure_lt_top _ _)
  have hAcross (k : ℕ) : traceAdvance K k (L k) = traceAdvance γ.condKernel k (L k) :=
    physical_traceAdvance_congr γ K hK k (L k) (hL k)
  have hF (k : ℕ) : ∀ᵐ w ∂traceAdvance γ.condKernel k (L k),
      h (traceLast (k+1) w) = directedAcceptance γ (traceLast (k+1) w) := by
    let _ := hLF k
    exact ae_of_ae_map (measurable_traceLast (k+1)).aemeasurable
      (ae_mono (physical_traceAdvance_last_le γ k (L k) (hL k)) hh)
  have hLive (k : ℕ) : traceLive K h B k = L k := by
    induction k with
    | zero => rw [traceLive]; unfold L; rw [traceLive]
    | succ k ih =>
      change traceLive K h B (k+1) = traceLive γ.condKernel (directedAcceptance γ) B (k+1)
      rw [traceLive.eq_2,traceLive.eq_2,ih,hAcross]
      exact withDensity_congr_ae (hF k)
  refine ⟨hLive n,?_⟩
  rw [traceExit.eq_1,traceExit.eq_1,hLive,hAcross]
  exact withDensity_congr_ae ((hF n).mono fun _ h => congrArg (fun q : ℝ≥0∞ => 1-q) h)

end FixedTraceIdentification

#print axioms physical_trace_live_exit_congr

section DirectedExitKernel

variable [StandardBorelSpace Z] [Nonempty Z]
variable [MeasurableSpace.CountableOrCountablyGenerated A Z]

/-- The literal exiting history measures in fixed-input path accounting
are jointly Borel kernels, simultaneously for every parameter and every
length. No exceptional set in the parameter space is discarded. -/
theorem physical_parametric_directed_exit_kernels
    (Γ : Kernel A (Z × Z)) [IsFiniteKernel Γ] :
    ∃ E : (n : ℕ) → Kernel A (TraceHistory Z (n+1)),
      ∀ a n, E n a = traceExit (Γ a).condKernel (directedAcceptance (Γ a))
        ((Γ a).fst-directedCommon (Γ a)) n := by
  obtain ⟨b,hFin,h,hm,hBound,hInput⟩ := physical_parametric_directed_inputs Γ
  let _ := hFin
  refine ⟨physicalExitTraceKernel Γ.condKernel h hm hBound b,?_⟩
  intro a n
  let K := Γ.condKernel.comap (fun z => (a,z)) measurable_prodMk_left
  let g (z : Z) := h (a,z)
  have hK : K =ᵐ[(Γ a).fst] (Γ a).condKernel := by
    filter_upwards [(hInput a).2.1] with z hz
    change (Γ.condKernel.comap (fun z => (a,z)) measurable_prodMk_left) z = _
    rw [Kernel.comap_apply]
    exact hz
  have he (k : ℕ) :
      K.comap (traceLast k) (measurable_traceLast k) =
        Γ.condKernel.comap (fun w : TraceHistory Z k => (a,traceLast k w))
          (measurable_const.prodMk (measurable_traceLast k)) := by
    ext x s hs
    simp only [K,Kernel.comap_apply]
  have hLive (k : ℕ) :
      (physicalLiveTraceKernel Γ.condKernel h hm hBound b k).1 a =
        traceLive K g (b a) k := by
    induction k with
    | zero =>
      rw [physicalLiveTraceKernel_zero,traceLive]
      rfl
    | succ k ih =>
      rw [physicalLiveTraceKernel_succ,traceLive.eq_2,ih,traceAdvance,he]
      rfl
  have heq : physicalExitTraceKernel Γ.condKernel h hm hBound b n a = traceExit K g (b a) n := by
    rw [physicalExitTraceKernel_apply,hLive,traceExit.eq_1,← he]
    unfold traceAdvance
    rfl
  rw [heq,(hInput a).1]
  exact (physical_trace_live_exit_congr (Γ a) K hK g (hInput a).2.2 n).2

end DirectedExitKernel

#print axioms physical_parametric_directed_exit_kernels

noncomputable def physicalKernelScaledRestriction (κ : Kernel A Z)
    (r : A → ℝ≥0∞) (hr : Measurable r) (s : Set Z) (hs : MeasurableSet s) : Kernel A Z :=
  ⟨fun a => r a • (κ a).restrict s,
    Measure.measurable_of_measurable_coe _ (fun t ht => by
      simp_rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply ht]
      exact hr.mul (κ.measurable_coe (ht.inter hs)))⟩

theorem physicalKernelScaledRestriction_apply (κ : Kernel A Z)
    (r : A → ℝ≥0∞) (hr : Measurable r) (s : Set Z) (hs : MeasurableSet s) (a : A) :
    physicalKernelScaledRestriction κ r hr s hs a = r a • (κ a).restrict s := by
  simp only [physicalKernelScaledRestriction,Kernel.coe_mk]

section DirectedParametricCut

variable [StandardBorelSpace Z] [Nonempty Z]
variable [MeasurableSpace.CountableOrCountablyGenerated A Z]

/-- The literal jointly Borel scaled crossing-history bank. Each fibre
has exactly the desired mass and is a sublaw of the corresponding
actual terminating history, with its original endpoints in the cut. -/
theorem physical_parametric_directed_cut_kernels
    (Γ : Kernel A (Z × Z)) [IsFiniteKernel Γ] (L : Set Z) (hL : MeasurableSet L)
    (d : A → ℝ≥0∞) (hd : Measurable d)
    (hBound : ∀ a, d a ≤ directedEndpointMeasure (Γ a) (L ×ˢ Lᶜ)) :
    let cut (n : ℕ) := (fun w : TraceHistory Z (n+1) => (traceFirst (n+1) w,traceLast (n+1) w)) ⁻¹' (L ×ˢ Lᶜ)
    ∃ H : (n : ℕ) → Kernel A (TraceHistory Z (n+1)),
      (∀ a, (∑' n, H n a univ) = d a) ∧
      ∀ a n, H n a ≤ traceExit (Γ a).condKernel (directedAcceptance (Γ a))
        ((Γ a).fst-directedCommon (Γ a)) n ∧ H n a (cut n)ᶜ = 0 := by
  intro cut
  obtain ⟨E,hE⟩ := physical_parametric_directed_exit_kernels Γ
  have hs (n : ℕ) : MeasurableSet (cut n) :=
    ((measurable_traceFirst _).prodMk (measurable_traceLast _)) (hL.prod hL.compl)
  let m (a : A) : ℝ≥0∞ := ∑' n, E n a (cut n)
  have hm' : Measurable m := Measurable.tsum (fun n => (E n).measurable_coe (hs n))
  have hm (a : A) : m a = directedEndpointMeasure (Γ a) (L ×ˢ Lᶜ) := by
    unfold m directedEndpointMeasure traceEndpointLaw
    rw [Measure.sum_apply _ (hL.prod hL.compl)]
    apply tsum_congr
    intro n
    rw [hE,Measure.map_apply ((measurable_traceFirst _).prodMk (measurable_traceLast _)) (hL.prod hL.compl)]
  have hFin (a : A) : m a ≠ ⊤ := by
    let _ := directedEndpointMeasure_finite (Γ a)
    rw [hm]
    exact measure_ne_top _ _
  let r (a : A) := d a / m a
  have hr : Measurable r := hd.div hm'
  have hrBound (a : A) : r a ≤ 1 := by
    change d a / m a ≤ 1
    by_cases h₀ : m a = 0
    · have hd₀ : d a = 0 := le_zero_iff.mp (h₀ ▸ (hm a).symm ▸ hBound a)
      simp [hd₀]
    · exact (ENNReal.div_le_div_right ((hm a).symm ▸ hBound a) _).trans_eq (ENNReal.div_self h₀ (hFin a))
  let H (n : ℕ) := physicalKernelScaledRestriction (E n) r hr (cut n) (hs n)
  have hH (n : ℕ) (a : A) : H n a = r a • (E n a).restrict (cut n) :=
    physicalKernelScaledRestriction_apply _ _ _ _ _ _
  refine ⟨H,?_,?_⟩
  · intro a
    simp_rw [hH,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ]
    rw [ENNReal.tsum_mul_left]
    change r a * m a = d a
    by_cases h₀ : m a = 0
    · have hd₀ : d a = 0 := le_zero_iff.mp (h₀ ▸ (hm a).symm ▸ hBound a)
      rw [hd₀,h₀,mul_zero]
    · exact ENNReal.div_mul_cancel h₀ (hFin a)
  · intro a n
    rw [hH]
    refine ⟨?_,?_⟩
    · rw [← hE]
      exact submeasure_scale_restrict_le _ _ _ (hrBound a)
    · rw [Measure.smul_apply,Measure.restrict_apply (hs n).compl,Set.compl_inter_self,
        measure_empty,smul_zero]

end DirectedParametricCut

#print axioms physical_parametric_directed_cut_kernels

section RawCrossingReadback

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

set_option maxHeartbeats 2000000 in
/-- Any calibrated crossing-history bank, not merely one chosen by
classical selection, decodes to the same physical budget certificate. -/
theorem directed_physical_word_bank_from_crossing (R : X → Y → Prop)
    (hR : MeasurableSet {z : X × Y | R z.1 z.2})
    (x₀ : X) (y₀ : Y) (σ π : Measure (X × Y)) [IsFiniteMeasure σ] [IsFiniteMeasure π]
    (hs : ∀ᵐ z ∂σ, R z.1 z.2) (hp : ∀ᵐ z ∂π, R z.1 z.2)
    (η : (n : ℕ) → Measure (TraceHistory (TaggedNode X Y) (n+1)))
    (hMass : (∑' n, η n univ) = σ univ - π univ)
    (hEta : let _ : Nonempty (TaggedNode X Y) := ⟨false,x₀,y₀⟩
       let γ := directedBipartiteFlow x₀ y₀ σ π
       ∀ n, η n ≤ traceExit γ.condKernel (directedAcceptance γ) (γ.fst-directedCommon γ) n ∧
        η n ((fun z : TraceHistory (TaggedNode X Y) (n+1) =>
          (traceFirst (n+1) z,traceLast (n+1) z)) ⁻¹'
          (leftTag X Y ×ˢ (leftTag X Y)ᶜ))ᶜ = 0) :
    (∀ n, ∀ᵐ w ∂η n, (traceFirst (n+1) w).1 = false ∧ (traceLast (n+1) w).1 = true) ∧
    (∀ k, η (2*k+1) = 0) ∧
    let B (k : ℕ) := (η (2*k)).map (readTaggedWord k)
    (∑' k, B k univ) = σ univ - π univ ∧
    ∀ k, ∀ᵐ w ∂B k, (∀ i : Fin (k+1), R (w.1 i) (w.2 i)) ∧
      (∀ i : Fin k, R (w.1 i.succ) (w.2 i.castSucc)) := by
  let _ : Nonempty (TaggedNode X Y) := ⟨false,x₀,y₀⟩
  let γ := directedBipartiteFlow x₀ y₀ σ π
  let L := leftTag X Y
  let cut (n : ℕ) := (fun z : TraceHistory (TaggedNode X Y) (n+1) =>
    (traceFirst (n+1) z,traceLast (n+1) z)) ⁻¹' (L ×ˢ Lᶜ)
  have hFlow : ∀ᵐ z ∂γ, taggedEdge R z := bipartite_flow_supported R hR x₀ y₀ σ π hs hp
  have hSupport (n : ℕ) :
      ∀ᵐ w ∂η n, traceSupported {z | taggedEdge R z} (n+1) w :=
    (directed_exiting_histories_supported γ hFlow n).filter_mono
      (Measure.absolutelyContinuous_of_le (hEta n).1).ae_le
  have hCross (n : ℕ) : ∀ᵐ w ∂η n, (traceFirst (n+1) w).1 = false ∧
      (traceLast (n+1) w).1 = true := by
    have hh : ∀ᵐ w ∂η n, w ∈ cut n := ae_iff.mpr (hEta n).2
    refine hh.mono fun w hw => ⟨hw.1,?_⟩
    have hv : (traceLast (n+1) w).1 ≠ false := hw.2
    exact Bool.eq_true_of_ne_false hv
  have hZero (k : ℕ) : η (2*k+1) Set.univ = 0 := by
    have hfalse : ∀ᵐ w ∂η (2*k+1), False := by
      filter_upwards [hCross (2*k+1),hSupport (2*k+1)] with w hLR hP
      have hOdd := traceTagged_oddLength R (2*k+1+1) w hP hLR.1 hLR.2
      omega
    simpa using (ae_iff.mp hfalse)
  have hOddZero (k : ℕ) : η (2*k+1) = 0 := by
    ext s hs
    calc
      _ = 0 := measure_mono_null (Set.subset_univ s) (hZero k)
      _ = _ := by simp
  let B (k : ℕ) := (η (2*k)).map (readTaggedWord k)
  refine ⟨hCross,hOddZero,?_,?_⟩
  · change (∑' k, B k Set.univ) = _
    have he (k : ℕ) : B k Set.univ = η (2*k) Set.univ := by
      rw [show B k = (η (2*k)).map (readTaggedWord k) from rfl,
        Measure.map_apply (measurable_readTaggedWord k) MeasurableSet.univ,Set.preimage_univ]
    simp_rw [he]
    have hAll := tsum_even_add_odd (f := fun n => η n Set.univ) ENNReal.summable ENNReal.summable
    simpa [hZero] using hAll.trans hMass
  · intro k
    have hMe1 : MeasurableSet {w : (Fin (k+1) → X) × (Fin (k+1) → Y) |
        ∀ i : Fin (k+1), R (w.1 i) (w.2 i)} := by
      rw [show {w : (Fin (k+1) → X) × (Fin (k+1) → Y) | ∀ i : Fin (k+1), R (w.1 i) (w.2 i)} =
          ⋂ i, (fun w => (w.1 i,w.2 i)) ⁻¹' {z : X × Y | R z.1 z.2} by ext; simp]
      exact MeasurableSet.iInter (fun i =>
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)) hR)
    have hMe2 : MeasurableSet {w : (Fin (k+1) → X) × (Fin (k+1) → Y) |
        ∀ i : Fin k, R (w.1 i.succ) (w.2 i.castSucc)} := by
      rw [show {w : (Fin (k+1) → X) × (Fin (k+1) → Y) |
          ∀ i : Fin k, R (w.1 i.succ) (w.2 i.castSucc)} =
          ⋂ i : Fin k, (fun w => (w.1 i.succ,w.2 i.castSucc)) ⁻¹' {z : X × Y | R z.1 z.2} by ext; simp]
      exact MeasurableSet.iInter (fun i =>
        (((measurable_pi_apply i.succ).comp measurable_fst).prodMk
          ((measurable_pi_apply i.castSucc).comp measurable_snd)) hR)
    change ∀ᵐ w ∂(η (2*k)).map (readTaggedWord k), _
    apply (ae_map_iff (measurable_readTaggedWord k).aemeasurable (hMe1.inter hMe2)).mpr
    exact ((hCross (2*k)).and (hSupport (2*k))).mono
      (fun w hw => readTaggedWord_edges R k w hw.2 hw.1.1)

end RawCrossingReadback

#print axioms directed_physical_word_bank_from_crossing


private theorem param_traceExit_congr_measure
    [StandardBorelSpace Z] [Nonempty Z] {μ ν : Measure (Z × Z)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) (n : ℕ) :
    traceExit μ.condKernel (directedAcceptance μ) (μ.fst-directedCommon μ) n =
    traceExit ν.condKernel (directedAcceptance ν) (ν.fst-directedCommon ν) n := by
  subst ν
  rfl

section ParametricBipartiteRaw

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

/-- The original unshortened physical path account, jointly Borel in
all finite input kernels and the moving Borel relation. No Borel
choice of a maximum is used to construct these actual path laws. -/
theorem physical_parametric_raw_path_account
    (R : Set (A × (X × Y))) (hR : MeasurableSet R)
    (x₀ : X) (y₀ : Y) (σ π : Kernel A (X × Y)) [IsFiniteKernel σ] [IsFiniteKernel π]
    (α : Kernel A X) (β : Kernel A Y)
    (hσX : ∀ a, (σ a).fst ≤ α a) (hσY : ∀ a, (σ a).snd ≤ β a)
    (hπX : ∀ a, (π a).fst ≤ α a) (hπY : ∀ a, (π a).snd ≤ β a)
    (hσ : ∀ a, ∀ᵐ z ∂σ a, (a,z) ∈ R) (hπ : ∀ a, ∀ᵐ z ∂π a, (a,z) ∈ R) :
    ∃ B : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)),
      ∀ a, let C : PhysicalPathBank X Y := fun n => B n a
        pathStartLaw C univ = σ a univ - π a univ ∧
        pathStartLaw C ≤ α a - (π a).fst ∧ pathEndLaw C ≤ β a - (π a).snd ∧
        pathBackwardLaw C ≤ π a ∧
        ∀ n, ∀ᵐ w ∂C n, (∀ i : Fin (n+1), (a,(w.1 i,w.2 i)) ∈ R) ∧
          (∀ i : Fin n, (a,(w.1 i.succ,w.2 i.castSucc)) ∈ R) := by
  let _ : Nonempty X := ⟨x₀⟩
  let _ : Nonempty Y := ⟨y₀⟩
  let L := leftTag X Y
  have hL : MeasurableSet L := measurable_leftTag
  let _ : Nonempty (TaggedNode X Y) := ⟨false,x₀,y₀⟩
  let Γ : Kernel A (TaggedNode X Y × TaggedNode X Y) :=
    σ.map (forwardTag x₀ y₀) + π.map (reverseTag x₀ y₀)
  let _ : IsFiniteKernel Γ := by unfold Γ; infer_instance
  have hΓ (a : A) : Γ a = directedBipartiteFlow x₀ y₀ (σ a) (π a) := by
    rw [show Γ = _ from rfl,add_apply,Kernel.map_apply σ (measurable_forwardTag x₀ y₀),
      Kernel.map_apply π (measurable_reverseTag x₀ y₀)]
    rfl
  let d (a : A) := σ a univ - π a univ
  have hd : Measurable d := (σ.measurable_coe MeasurableSet.univ).sub (π.measurable_coe MeasurableSet.univ)
  have hBound (a : A) : d a ≤ directedEndpointMeasure (Γ a) (L ×ˢ Lᶜ) := by
    have h := directed_cut_gain (Γ a) L hL
    obtain ⟨h1,h2⟩ := directedBipartiteFlow_left_balances x₀ y₀ (σ a) (π a)
    have hF := (congrArg (fun μ : Measure (TaggedNode X Y × TaggedNode X Y) => μ.fst L) (hΓ a)).trans h1
    have hS := (congrArg (fun μ : Measure (TaggedNode X Y × TaggedNode X Y) => μ.snd L) (hΓ a)).trans h2
    rwa [hF,hS] at h
  obtain ⟨H,hMass,hH⟩ := physical_parametric_directed_cut_kernels Γ L hL d hd hBound
  let B (k : ℕ) := (H (2*k)).map (readTaggedWord k)
  refine ⟨B,?_⟩
  intro a
  let P (x : X) (y : Y) := (a,(x,y)) ∈ R
  have hP : MeasurableSet {z : X × Y | P z.1 z.2} := measurable_prodMk_left hR
  let η (n : ℕ) := H n a
  have hEta (n : ℕ) :
      η n ≤ traceExit (directedBipartiteFlow x₀ y₀ (σ a) (π a)).condKernel
        (directedAcceptance (directedBipartiteFlow x₀ y₀ (σ a) (π a)))
        ((directedBipartiteFlow x₀ y₀ (σ a) (π a)).fst -
          directedCommon (directedBipartiteFlow x₀ y₀ (σ a) (π a))) n ∧
      η n ((fun z : TraceHistory (TaggedNode X Y) (n+1) => (traceFirst (n+1) z,traceLast (n+1) z)) ⁻¹'
        (L ×ˢ Lᶜ))ᶜ = 0 := by
    have hh := hH a n
    exact ⟨hh.1.trans_eq (param_traceExit_congr_measure (hΓ a) n),hh.2⟩
  let C (k : ℕ) := (η (2*k)).map (readTaggedWord k)
  have hB (k : ℕ) : B k a = C k := Kernel.map_apply _ (measurable_readTaggedWord k) a
  obtain ⟨hCross,hOdd,hMass',hWord⟩ := directed_physical_word_bank_from_crossing
    P hP x₀ y₀ (σ a) (π a) (hσ a) (hπ a) η (hMass a) hEta
  have hCross' (n : ℕ) : ∀ᵐ w ∂η n, traceFirst (n+1) w ∈ L ∧ traceLast (n+1) w ∉ L :=
    (hCross n).mono (fun _ hw => ⟨hw.1,fun he => Bool.noConfusion (hw.2.symm.trans he)⟩)
  obtain ⟨hStart,hEnd⟩ := directed_cut_selected_endpoint_budgets
    (directedBipartiteFlow x₀ y₀ (σ a) (π a)) L hL η (fun n => (hEta n).1) hCross'
  obtain ⟨hA,hD⟩ := bipartite_residual_endpoint_budgets x₀ y₀ (σ a) (π a) (α a) (β a)
    (hσX a) (hπX a) (hσY a) (hπY a) _ _ hStart hEnd
  have hBack := directed_typed_bank_backward_le x₀ y₀ (σ a) (π a) P hP (hσ a) (hπ a)
    η (fun n => (hEta n).1) (fun k => (hCross (2*k)).mono (fun _ hw => hw.1))
  have he : (fun n => B n a) = C := funext hB
  rw [he]
  exact ⟨(pathBank_start_mass C).trans hMass',(pathBank_start_read η hOdd).le.trans hA,
    (pathBank_end_read η hOdd).le.trans hD,hBack,hWord⟩

end ParametricBipartiteRaw

#print axioms physical_parametric_raw_path_account

section ParametricFiniteCutoff
variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private noncomputable def parametricTestedAdjacency (n : ℕ) (S : Set (A × (X × Y)))
    (z : A × PairInput n X Y) (i j : Fin (n+1)) : Bool := by
  classical
  exact if (z.1,(z.2.1 i,z.2.2 j)) ∈ S then true else false

private theorem measurable_parametricTestedAdjacency (n : ℕ) (S : Set (A × (X × Y)))
    (hS : MeasurableSet S) : Measurable (parametricTestedAdjacency n S) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  have hMe : Measurable (fun z : A × PairInput n X Y => (z.1,(z.2.1 i,z.2.2 j))) :=
    measurable_fst.prodMk ((((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)).comp measurable_snd)
  simpa only [parametricTestedAdjacency] using
    (Measurable.ite (hMe hS) (measurable_const (a := true)) (measurable_const (a := false)))

/-- The original finite Boolean table construction, with the moving
Borel incidence section read before choosing any actual physical
shortcut. The witness still preserves both endpoints and never
creates a backward occurrence. -/
theorem measurable_parametric_cutoff_provenance (n : ℕ) (S : Set (A × (X × Y)))
    (hS : MeasurableSet S) [MeasurableSpace T]
    (observe : (k : ℕ) → (Fin k → X × Y) → T) (hObs : ∀ k, Measurable (observe k)) :
    ∃ F : A × PairInput n X Y → T, Measurable F ∧
      ∀ a (z : PairInput n X Y),
        let R (x : X) (y : Y) := (a,(x,y)) ∈ S
        let p := List.ofFn (fun i => (z.1 i,z.2 i))
        IsAlternating R p →
        ∃ (q : List (X × Y)) (ids : List (Fin (n+1) × Fin (n+1))),
          q = ids.map (pairMap z.1 z.2) ∧ IsAlternating R q ∧ IsShortcutFree R q ∧
          pathFirst q = pathFirst p ∧ pathLast q = pathLast p ∧
          (pathBackward q).Sublist (pathBackward p) ∧ q.length ≤ p.length ∧
          F (a,z) = observe q.length q.get := by
  let obs (D : Fin (n+1) → Fin (n+1) → Bool) (z : A × PairInput n X Y) :=
    let q := shortcutTemplate n D
    observe q.length (fun i => pairMap z.2.1 z.2.2 (q.get i))
  let F (z : A × PairInput n X Y) := obs (parametricTestedAdjacency n S z) z
  refine ⟨F,measurable_countable_branch _ (measurable_parametricTestedAdjacency n S hS) obs ?_,?_⟩
  · intro D
    apply (hObs _).comp
    refine Measurable.of_eval fun i => ?_
    exact (((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)).comp measurable_snd
  · intro a z R p hP
    let D := parametricTestedAdjacency n S (a,z)
    have he : (fun i j => D i j = true) = (fun i j => R (z.1 i) (z.2 j)) := by
      funext i j
      by_cases h : R (z.1 i) (z.2 j) <;> simp [D,parametricTestedAdjacency,R,h]
    have hI : IsAlternating (fun i j => D i j = true) (diagonalIndices n) := by
      rw [he,← alternating_pairMap_iff,diagonalIndices_map]
      exact hP
    have hQ := shortcutTemplate_spec n D hI
    let q₀ := shortcutTemplate n D
    let q := q₀.map (pairMap z.1 z.2)
    change IsAlternating (fun i j => D i j = true) q₀ ∧ IsShortcutFree (fun i j => D i j = true) q₀ ∧
      pathFirst q₀ = pathFirst (diagonalIndices n) ∧ pathLast q₀ = pathLast (diagonalIndices n) ∧
      (pathBackward q₀).Sublist (pathBackward (diagonalIndices n)) ∧ q₀.length ≤ (diagonalIndices n).length at hQ
    rw [he] at hQ
    have hp : (diagonalIndices n).map (pairMap z.1 z.2) = p := diagonalIndices_map n z
    refine ⟨q,q₀,rfl,(alternating_pairMap_iff R z.1 z.2 q₀).mpr hQ.1,
      shortcutFree_pairMap R z.1 z.2 q₀ hQ.2.1,?_,?_,?_,?_,?_⟩
    · rw [← hp,pathFirst_pairMap,pathFirst_pairMap,hQ.2.2.1]
    · rw [← hp,pathLast_pairMap,pathLast_pairMap,hQ.2.2.2.1]
    · rw [← hp,pathBackward_pairMap,pathBackward_pairMap]
      exact hQ.2.2.2.2.1.map _
    · rw [← hp,List.length_map,List.length_map]
      exact hQ.2.2.2.2.2
    · change observe q₀.length (fun i => pairMap z.1 z.2 (q₀.get i)) = observe q.length q.get
      let t : Σ k, Fin k → X × Y := ⟨q₀.length,fun i => pairMap z.1 z.2 (q₀.get i)⟩
      have hqq : List.equivSigmaTuple.symm t = q := by
        change List.ofFn (fun i => pairMap z.1 z.2 (q₀.get i)) = q
        rw [← Function.comp_def,← List.map_ofFn,List.ofFn_get]
      have heq : t = List.equivSigmaTuple q := by
        calc
          _ = List.equivSigmaTuple (List.equivSigmaTuple.symm t) :=
            (List.equivSigmaTuple.apply_symm_apply t).symm
          _ = List.equivSigmaTuple q := congrArg List.equivSigmaTuple hqq
      exact congrArg (fun v : Σ k, Fin k → X × Y => observe v.1 v.2) heq

end ParametricFiniteCutoff

#print axioms measurable_parametric_cutoff_provenance

section ParametricPacking

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

noncomputable def physicalKernelReadout (κ : Kernel A U) [IsSFiniteKernel κ]
    (f : A × U → V) (hf : Measurable f) : Kernel A V :=
  ⟨fun a => (κ a).map (fun u => f (a,u)),
    Measure.measurable_of_measurable_coe _ (fun s hs => by
      have e (a : A) : (Measure.map (fun u => f (a,u)) (κ a)) s = (κ a) ((fun u => f (a,u)) ⁻¹' s) :=
        Measure.map_apply (hf.comp measurable_prodMk_left) hs
      simp_rw [e]
      exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hf hs))⟩

theorem physicalKernelReadout_apply (κ : Kernel A U) [IsSFiniteKernel κ]
    (f : A × U → V) (hf : Measurable f) (a : A) :
    physicalKernelReadout κ f hf a = (κ a).map (fun u => f (a,u)) := by
  simp only [physicalKernelReadout,Kernel.coe_mk]

noncomputable def physicalKernelFibre (κ : Kernel A V)
    (f : U → V) (hf : MeasurableEmbedding f) : Kernel A U :=
  ⟨fun a => (κ a).comap f,
    Measure.measurable_of_measurable_coe _ (fun s hs => by
      simp_rw [Measure.comap_apply f hf.injective (fun _ ht => hf.measurableSet_image' ht) _ hs]
      exact κ.measurable_coe (hf.measurableSet_image' hs))⟩

theorem physicalKernelFibre_apply (κ : Kernel A V) (f : U → V)
    (hf : MeasurableEmbedding f) (a : A) :
    physicalKernelFibre κ f hf a = (κ a).comap f := by
  simp only [physicalKernelFibre,Kernel.coe_mk]

end ParametricPacking

section ParametricPackRule

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem measurableSet_packedShortcutAbsence (S : Set (X × Y)) (hS : MeasurableSet S) :
    MeasurableSet {p : PackedPath X Y | packedNoShortcut S p} := by
  apply measurableSet_sigma_iff.mpr
  intro k
  have he : Sigma.mk k ⁻¹' {p : PackedPath X Y | packedNoShortcut S p} =
      ⋂ i : Fin k, ⋂ j : {j : Fin k // i < j},
        (fun w : Fin k → X × Y => ((w i).1,(w j.1).2)) ⁻¹' Sᶜ := by
    ext w
    change (∀ i j : Fin k, i < j → ((w i).1,(w j).2) ∉ S) ↔ _
    simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_compl_iff,Subtype.forall]
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    ((measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_snd.comp (measurable_pi_apply j.1))) hS.compl

set_option maxHeartbeats 2500000 in
/-- Parameterwise finite incidence shortening, moving-length Borel
recombination, and the exact physical calibration and no-shortcut
output of the recombined bank. -/
theorem physical_parametric_compress_path_bank
    (W : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)))
    (hFin : ∀ n, IsFiniteKernel (W n)) (S : Set (A × (X × Y))) (hS : MeasurableSet S)
    (x₀ : X) (y₀ : Y)
    (hInput : ∀ a n, ∀ᵐ w ∂W n a, (∀ i : Fin (n+1), (a,(w.1 i,w.2 i)) ∈ S) ∧
      (∀ i : Fin n, (a,(w.1 i.succ,w.2 i.castSucc)) ∈ S)) :
    ∃ C : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)),
      ∀ a, let B : PhysicalPathBank X Y := fun n => W n a
        let P : PhysicalPathBank X Y := fun n => C n a
        let Sa := {xy : X × Y | (a,xy) ∈ S}
        pathStartLaw P = pathStartLaw B ∧ pathEndLaw P = pathEndLaw B ∧
        pathBackwardLaw P ≤ pathBackwardLaw B ∧
        (∀ n : ℕ, physicalRepairDepth Sa < (n : ℝ≥0∞) → P n = 0) ∧
        (∀ n, ∀ᵐ w ∂P n, IsShortcutFree (fun x y => (a,(x,y)) ∈ S) (rawWord n w)) ∧
        ∀ᵐ z ∂pathForwardLaw P, (a,z) ∈ S := by
  let obs (k : ℕ) (w : Fin k → X × Y) : PackedPath X Y := ⟨k,w⟩
  have hObs (k : ℕ) : Measurable (obs k) := measurable_sigma_mk_local k
  choose F hF hSpec using fun n => measurable_parametric_cutoff_provenance n S hS obs hObs
  let _ (n : ℕ) := hFin n
  let Q := Kernel.sum fun n => physicalKernelReadout (W n) (F n) (hF n)
  have hQ (a : A) : Q a = Measure.sum fun n => (W n a).map (fun w => F n (a,w)) := by
    rw [show Q = _ from rfl,Kernel.sum_apply]
    simp only [physicalKernelReadout_apply]
  let C (n : ℕ) := (physicalKernelFibre Q (Sigma.mk (n+1))
    (measurableEmbedding_sigma_mk_local (n+1))).map (splitPackedWord (n+1))
  refine ⟨C,?_⟩
  intro a B P Sa
  have hC : P = packedPathBank (Q a) := by
    funext n
    change C n a = _
    rw [show C n = _ from rfl,Kernel.map_apply _ (measurable_splitPackedWord _),
      physicalKernelFibre_apply]
    rfl
  have hSa : MeasurableSet Sa := measurable_prodMk_left hS
  have hGood (n : ℕ) : ∀ᵐ w ∂B n, ∃ q : List (X × Y),
      IsAlternating (fun x y => (a,(x,y)) ∈ S) q ∧
      IsShortcutFree (fun x y => (a,(x,y)) ∈ S) q ∧
      pathFirst q = pathFirst (rawWord n w) ∧ pathLast q = pathLast (rawWord n w) ∧
      (pathBackward q).Sublist (pathBackward (rawWord n w)) ∧ F n (a,w) = ⟨q.length,q.get⟩ := by
    filter_upwards [hInput a n] with w hw
    have hp : IsAlternating (fun x y => (a,(x,y)) ∈ S) (rawWord n w) := by
      refine ⟨mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _),?_,?_⟩
      · intro e he
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
        exact hw.1 i
      · rw [rawWord,pathBackward_ofFn]
        intro e he
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
        exact hw.2 i
    obtain ⟨q,_,_,hQAlt,hQShort,hFirst,hLast,hBack,_,hO⟩ := hSpec n a w hp
    exact ⟨q,hQAlt,hQShort,hFirst,hLast,hBack,hO⟩
  have hD := (physicalRepairDepth_le_iff Sa _).mp (le_refl (physicalRepairDepth Sa))
  have hCore (n : ℕ) : ∀ᵐ w ∂B n, ∃ q : List (X × Y), q ≠ [] ∧
      (∀ e ∈ q, e ∈ Sa) ∧ ((q.length-1 : ℕ) : ℝ≥0∞) ≤ physicalRepairDepth Sa ∧
      pathFirst q = pathFirst (rawWord n w) ∧ pathLast q = pathLast (rawWord n w) ∧
      (pathBackward q).Sublist (pathBackward (rawWord n w)) ∧ F n (a,w) = ⟨q.length,q.get⟩ := by
    filter_upwards [hGood n] with w hw
    obtain ⟨q,hA,hS',hFirst,hLast,hBack,hEq⟩ := hw
    exact ⟨q,hA.1,hA.2.1,hD q hA hS',hFirst,hLast,hBack,hEq⟩
  have hSlice (n : ℕ) : Measurable (fun w => F n (a,w)) := (hF n).comp measurable_prodMk_left
  obtain ⟨Q',hQ',hFst,hSnd,hBwd,hCap,hPres⟩ := compressPhysicalPathBank B Sa hSa
    (physicalRepairDepth Sa) x₀ y₀ (fun n w => F n (a,w)) hSlice hCore
  have hEq : P = Q' := by rw [hC,hQ (a:=a),hQ']
  refine ⟨hEq.symm ▸ hFst,hEq.symm ▸ hSnd,hEq.symm ▸ hBwd,hEq.symm ▸ hCap,?_,hEq.symm ▸ hPres⟩
  have hShort : ∀ᵐ z ∂Q a, packedNoShortcut Sa z := by
    rw [hQ,Measure.ae_sum_iff]
    intro n
    apply (ae_map_iff (hSlice n).aemeasurable (measurableSet_packedShortcutAbsence Sa hSa)).mpr
    filter_upwards [hGood n] with w hw
    obtain ⟨q,_,hQShort,_,_,_,he⟩ := hw
    rw [he,packedNoShortcut_iff]
    simpa only [List.ofFn_get,Sa,Set.mem_ofPred_eq] using hQShort
  intro n
  rw [hC]
  have hMeasEmb : MeasurableEmbedding (splitPackedWord (X:=X) (Y:=Y) (n+1)) := by
    let e : (Fin (n+1) → X × Y) ≃ᵐ ((Fin (n+1) → X) × (Fin (n+1) → Y)) :=
      { toFun := splitPackedWord (n+1)
        invFun := fun w i => (w.1 i,w.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun := measurable_splitPackedWord _
        measurable_invFun := Measurable.of_eval fun i => measurable_pathFwd n i }
    exact e.measurableEmbedding
  apply hMeasEmb.ae_map_iff.mpr
  filter_upwards [packedAE_each_fibre hShort (n+1)] with w hw
  exact (packedNoShortcut_iff Sa ⟨n+1,w⟩).mp hw

end ParametricPackRule

#print axioms physical_parametric_compress_path_bank

section JointPhysicalAccount

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

/-- Jointly Borel physical path accounting and flip for finite kernels.
There is no selection of kernels only almost everywhere in the
parameter. Actual edge occurrence budgets, original Borel relation,
exact gain, and full variation hold in every fibre. -/
theorem physical_parametric_sharp_repair_account
    (R : Set (A × (X × Y))) (hR : MeasurableSet R)
    (x₀ : X) (y₀ : Y) (σ π : Kernel A (X × Y)) [IsFiniteKernel σ] [IsFiniteKernel π]
    (α : Kernel A X) (β : Kernel A Y) [IsFiniteKernel α] [IsFiniteKernel β]
    (hσX : ∀ a, (σ a).fst ≤ α a) (hσY : ∀ a, (σ a).snd ≤ β a)
    (hπX : ∀ a, (π a).fst ≤ α a) (hπY : ∀ a, (π a).snd ≤ β a)
    (hσ : ∀ a, ∀ᵐ z ∂σ a, (a,z) ∈ R) (hπ : ∀ a, ∀ᵐ z ∂π a, (a,z) ∈ R) :
    ∃ C : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)),
      ∃ ρ : Kernel A (X × Y), ∃ (_ : IsFiniteKernel ρ),
      ∀ a, let B : PhysicalPathBank X Y := fun n => C n a
        let S := {z : X × Y | (a,z) ∈ R}
        let δ := σ a univ - π a univ
        let d := physicalRepairDepth S
        pathStartLaw B univ = δ ∧ pathStartLaw B ≤ α a - (π a).fst ∧
        pathEndLaw B ≤ β a - (π a).snd ∧ pathBackwardLaw B ≤ π a ∧
        (∀ n, ∀ᵐ w ∂B n, IsAlternating (fun x y => (a,(x,y)) ∈ R) (rawWord n w) ∧
          IsShortcutFree (fun x y => (a,(x,y)) ∈ R) (rawWord n w)) ∧
        (∀ k : ℕ, (∑' n : ℕ, if k < n then B n univ else 0) ≤ π a univ / (k+1 : ℕ)) ∧
        ρ a = flipPhysicalPaths (π a) B ∧
        (ρ a).fst ≤ α a ∧ (ρ a).snd ≤ β a ∧ (∀ᵐ z ∂ρ a, (a,z) ∈ R) ∧
        ρ a univ = π a univ + δ ∧
        ((ρ a).toSignedMeasure - (π a).toSignedMeasure).totalVariation univ ≤ δ + 2*min (d*δ) (π a univ) := by
  obtain ⟨W,hW⟩ := physical_parametric_raw_path_account R hR x₀ y₀ σ π α β hσX hσY hπX hπY hσ hπ
  have hWF (n : ℕ) : IsFiniteKernel (W n) := by
    refine ⟨σ.bound,σ.bound_lt_top,?_⟩
    intro a
    have hz := (hW a).1
    rw [pathBank_start_mass] at hz
    calc
      _ ≤ ∑' j, W j a univ := ENNReal.le_tsum n
      _ = σ a univ - π a univ := hz
      _ ≤ σ.bound := tsub_le_self.trans (σ.measure_le_bound a _)
  obtain ⟨C,hC⟩ := physical_parametric_compress_path_bank W hWF R hR x₀ y₀ (fun a => (hW a).2.2.2.2)
  let B (a : A) : PhysicalPathBank X Y := fun n => C n a
  let back := Kernel.sum (fun n => Kernel.sum (fun i : Fin n => (C n).map (pathBwd n i)))
  let fwd := Kernel.sum (fun n => Kernel.sum (fun i : Fin (n+1) => (C n).map (pathFwd n i)))
  have hBack (a : A) : back a = pathBackwardLaw (B a) := by
    unfold back pathBackwardLaw B
    simp_rw [Kernel.sum_apply,Kernel.map_apply _ (measurable_pathBwd _ _),Measure.sum_fintype]
  have hFwd (a : A) : fwd a = pathForwardLaw (B a) := by
    unfold fwd pathForwardLaw B
    simp_rw [Kernel.sum_apply,Kernel.map_apply _ (measurable_pathFwd _ _),Measure.sum_fintype]
  have hBwd (a : A) : pathBackwardLaw (B a) ≤ π a := ((hC a).2.2.1).trans (hW a).2.2.2.1
  have hBK : back ≤ π := fun a => (hBack a).symm ▸ hBwd a
  let _ : IsFiniteKernel back := isFiniteKernel_of_le hBK
  let ρ := physicalKernelSub π back hBK + fwd
  have hρ (a : A) : ρ a = flipPhysicalPaths (π a) (B a) := by
    unfold ρ
    rw [add_apply,physicalKernelSub_apply,hBack,hFwd,flipPhysicalPaths]
  have hEnds (a : A) : pathStartLaw (B a) univ = σ a univ - π a univ ∧
      pathStartLaw (B a) ≤ α a - (π a).fst ∧ pathEndLaw (B a) ≤ β a - (π a).snd := by
    rw [(hC a).1,(hC a).2.1]
    exact ⟨(hW a).1,(hW a).2.1,(hW a).2.2.1⟩
  have hCert (a : A) := flipPhysicalPaths_certificate (π a) (B a) (α a) (β a)
    (hBwd a) (hEnds a).2.1 (hEnds a).2.2 (hπX a) (hπY a)
    (fun x y => (a,(x,y)) ∈ R) (hπ a) (hC a).2.2.2.2.2
    (physicalRepairDepth {z | (a,z) ∈ R}) (hC a).2.2.2.1
  have hFinite : IsFiniteKernel ρ := by
    refine ⟨α.bound,α.bound_lt_top,?_⟩
    intro a
    obtain ⟨_,hA,_,_,_,_⟩ := hCert a
    rw [hρ]
    exact (show (flipPhysicalPaths (π a) (B a)) univ ≤ α a univ by
      have he := hA univ
      rwa [Measure.fst_univ] at he).trans (α.measure_le_bound a _)
  let _ := hFinite
  refine ⟨C,ρ,hFinite,?_⟩
  intro a
  refine ⟨(hEnds a).1,(hEnds a).2.1,(hEnds a).2.2,hBwd a,?_,?_,hρ a,?_⟩
  · intro n
    have hFront (i : Fin (n+1)) : ∀ᵐ w ∂B a n, pathFwd n i w ∈ {z | (a,z) ∈ R} := by
      have hf : ∀ᵐ z ∂pathForwardLaw (B a), (a,z) ∈ R := (hC a).2.2.2.2.2
      have hh := Measure.ae_sum_iff.mp hf n
      rw [← Measure.sum_fintype] at hh
      exact ae_of_ae_map (measurable_pathFwd n i).aemeasurable (Measure.ae_sum_iff.mp hh i)
    have hOld (i : Fin n) : ∀ᵐ w ∂B a n, pathBwd n i w ∈ {z | (a,z) ∈ R} := by
      have hb : ∀ᵐ z ∂pathBackwardLaw (B a), (a,z) ∈ R := ae_mono (hBwd a) (hπ a)
      have hh := Measure.ae_sum_iff.mp hb n
      rw [← Measure.sum_fintype] at hh
      exact ae_of_ae_map (measurable_pathBwd n i).aemeasurable (Measure.ae_sum_iff.mp hh i)
    filter_upwards [ae_all_iff.mpr hFront,ae_all_iff.mpr hOld,(hC a).2.2.2.2.1 n] with w hf hb hs
    refine ⟨⟨mt List.ofFn_eq_nil_iff.1 (Nat.succ_ne_zero _),?_,?_⟩,hs⟩
    · intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact hf i
    · rw [rawWord,pathBackward_ofFn]
      intro e he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
      exact hb i
  · intro k
    apply (pathBank_tail_mass (B a) k).trans
    have h := hBwd a univ
    gcongr
  · obtain ⟨fin,hα,hβ,hSupport,hMass,hVar⟩ := hCert a
    simp only [hρ a]
    rw [(hEnds a).1] at hMass hVar
    exact ⟨hα,hβ,hSupport,hMass,hVar⟩

end JointPhysicalAccount

#print axioms physical_parametric_sharp_repair_account

section BorelCountablePaste
open scoped Classical

variable {V : Type*} [MeasurableSpace V]

private noncomputable def firstDomain (D : ℕ → Set A) (hE : ∀ a, ∃ n, a ∈ D n) : A → ℕ := by
  classical
  exact fun a => Nat.find (hE a)

omit [MeasurableSpace A] in
private theorem firstDomain_mem (D : ℕ → Set A) (hE : ∀ a, ∃ n, a ∈ D n) (a : A) :
    a ∈ D (firstDomain D hE a) := by
  classical
  unfold firstDomain
  exact Nat.find_spec (hE a)

private theorem measurable_first_domain (D : ℕ → Set A) (hD : ∀ n, MeasurableSet (D n))
    (hE : ∀ a, ∃ n, a ∈ D n) :
    Measurable (firstDomain D hE) := by
  classical
  let j := firstDomain D hE
  apply measurable_to_countable
  intro b
  have he : j ⁻¹' {j b} = D (j b) ∩ ⋂ i : Fin (j b), (D i)ᶜ := by
    ext a
    have hf : j a = j b ↔ a ∈ D (j b) ∧ ∀ n < j b, a ∉ D n := by
      unfold j firstDomain
      exact Nat.find_eq_iff (hE a)
    rw [Set.mem_preimage,Set.mem_singleton_iff,hf,Set.mem_inter_iff]
    simp only [Set.mem_iInter,Set.mem_compl_iff]
    constructor
    · exact fun h => ⟨h.1,fun i => h.2 i i.isLt⟩
    · exact fun h => ⟨h.1,fun n hn => h.2 ⟨n,hn⟩⟩
  rw [he]
  exact (hD (j b)).inter (MeasurableSet.iInter fun i => (hD i).compl)

/-- Borel paste of genuine kernels on countably many measurable
domains, retaining the selected local evaluation at every point. -/
noncomputable def physicalKernelPaste (D : ℕ → Set A) (hD : ∀ n, MeasurableSet (D n))
    (j : A → ℕ) (hj : Measurable j) (hc : ∀ a, a ∈ D (j a))
    (K : (n : ℕ) → Kernel ↑(D n) V) : Kernel A V := by
  classical
  let branch (n : ℕ) (a : A) : Measure V :=
    if ha : a ∈ D n then K n ⟨a,ha⟩ else 0
  have hbranch (n : ℕ) : Measurable (branch n) :=
    (K n).measurable.dite measurable_const (hD n)
  let out (a : A) := K (j a) ⟨a,hc a⟩
  have he : out = fun a => branch (j a) a := by
    funext a
    simp only [branch,dite_eq_left (hc a)]
    rfl
  exact ⟨out,by rw [he]; exact measurable_countable_branch j hj branch hbranch⟩

theorem physicalKernelPaste_apply (D : ℕ → Set A) (hD : ∀ n, MeasurableSet (D n))
    (j : A → ℕ) (hj : Measurable j) (hc : ∀ a, a ∈ D (j a))
    (K : (n : ℕ) → Kernel ↑(D n) V) (a : A) :
    physicalKernelPaste D hD j hj hc K a = K (j a) ⟨a,hc a⟩ := by
  simp only [physicalKernelPaste,Kernel.coe_mk]

end BorelCountablePaste

#print axioms physicalKernelPaste_apply

section CompleteJointLocalFinite
open scoped Classical

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y]

set_option maxHeartbeats 3500000 in
/-- Full Borel-in-data path account on pointwise finite families. No
uniform total bound or reference probability on the parameters is
required. Countably many mass domains are pasted without changing
any law at any parameter. -/
theorem physical_borel_sharp_repair_account
    (R : Set (A × (X × Y))) (hR : MeasurableSet R)
    (x₀ : X) (y₀ : Y) (σ π : Kernel A (X × Y))
    (α : Kernel A X) (β : Kernel A Y)
    (fσ : ∀ a, IsFiniteMeasure (σ a)) (fπ : ∀ a, IsFiniteMeasure (π a))
    (fα : ∀ a, IsFiniteMeasure (α a)) (fβ : ∀ a, IsFiniteMeasure (β a))
    (hσX : ∀ a, (σ a).fst ≤ α a) (hσY : ∀ a, (σ a).snd ≤ β a)
    (hπX : ∀ a, (π a).fst ≤ α a) (hπY : ∀ a, (π a).snd ≤ β a)
    (hσ : ∀ a, ∀ᵐ z ∂σ a, (a,z) ∈ R) (hπ : ∀ a, ∀ᵐ z ∂π a, (a,z) ∈ R) :
    ∃ C : (n : ℕ) → Kernel A ((Fin (n+1) → X) × (Fin (n+1) → Y)),
      ∃ ρ : Kernel A (X × Y),
      ∀ a, ∃ fin : IsFiniteMeasure (ρ a), letI := fin
       let _ := fπ a
       let B : PhysicalPathBank X Y := fun n => C n a
        let S := {z : X × Y | (a,z) ∈ R}
        let δ := σ a univ - π a univ
        let d := physicalRepairDepth S
        pathStartLaw B univ = δ ∧ pathStartLaw B ≤ α a - (π a).fst ∧
        pathEndLaw B ≤ β a - (π a).snd ∧ pathBackwardLaw B ≤ π a ∧
        (∀ n, ∀ᵐ w ∂B n, IsAlternating (fun x y => (a,(x,y)) ∈ R) (rawWord n w) ∧
          IsShortcutFree (fun x y => (a,(x,y)) ∈ R) (rawWord n w)) ∧
        (∀ k : ℕ, (∑' n : ℕ, if k < n then B n univ else 0) ≤ π a univ / (k+1 : ℕ)) ∧
        ρ a = flipPhysicalPaths (π a) B ∧
        (ρ a).fst ≤ α a ∧ (ρ a).snd ≤ β a ∧ (∀ᵐ z ∂ρ a, (a,z) ∈ R) ∧
        ρ a univ = π a univ + δ ∧
        ((ρ a).toSignedMeasure - (π a).toSignedMeasure).totalVariation univ ≤ δ + 2*min (d*δ) (π a univ) := by
  let m (a : A) := σ a univ + π a univ + α a univ + β a univ
  have hm : Measurable m :=
    (((σ.measurable_coe MeasurableSet.univ).add (π.measurable_coe MeasurableSet.univ)).add
      (α.measurable_coe MeasurableSet.univ)).add (β.measurable_coe MeasurableSet.univ)
  have hFin (a : A) : m a ≠ ⊤ := by
    let _ := fσ a
    let _ := fπ a
    let _ := fα a
    let _ := fβ a
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩,measure_ne_top _ _⟩,measure_ne_top _ _⟩
  let D (n : ℕ) := {a : A | m a ≤ (n : ℝ≥0∞)}
  have hD (n : ℕ) : MeasurableSet (D n) := measurableSet_le hm measurable_const
  have hE (a : A) : ∃ n, a ∈ D n := by
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hFin a)
    exact ⟨n,hn.le⟩
  let j := firstDomain D hE
  have hj : Measurable j := measurable_first_domain D hD hE
  have hc (a : A) : a ∈ D (j a) := firstDomain_mem D hE a
  let σ' (n : ℕ) := σ.comap (Subtype.val : D n → A) measurable_subtype_coe
  let π' (n : ℕ) := π.comap (Subtype.val : D n → A) measurable_subtype_coe
  let α' (n : ℕ) := α.comap (Subtype.val : D n → A) measurable_subtype_coe
  let β' (n : ℕ) := β.comap (Subtype.val : D n → A) measurable_subtype_coe
  have hMassσ (a : A) : σ a univ ≤ m a := by
    unfold m
    exact le_add_right (le_add_right (le_add_right le_rfl))
  have hMassπ (a : A) : π a univ ≤ m a := by
    unfold m
    exact le_add_right (le_add_right (le_add_left le_rfl))
  have hMassα (a : A) : α a univ ≤ m a := by
    unfold m
    exact le_add_right (le_add_left le_rfl)
  have hMassβ (a : A) : β a univ ≤ m a := by
    unfold m
    exact le_add_left le_rfl
  let _ (n : ℕ) : IsFiniteKernel (σ' n) := by
    refine ⟨n,by simp,?_⟩
    intro t
    simpa only [σ',Kernel.comap_apply] using (hMassσ t.1).trans t.2
  let _ (n : ℕ) : IsFiniteKernel (π' n) := by
    refine ⟨n,by simp,?_⟩
    intro t
    simpa only [π',Kernel.comap_apply] using (hMassπ t.1).trans t.2
  let _ (n : ℕ) : IsFiniteKernel (α' n) := by
    refine ⟨n,by simp,?_⟩
    intro t
    simpa only [α',Kernel.comap_apply] using (hMassα t.1).trans t.2
  let _ (n : ℕ) : IsFiniteKernel (β' n) := by
    refine ⟨n,by simp,?_⟩
    intro t
    simpa only [β',Kernel.comap_apply] using (hMassβ t.1).trans t.2
  let R' (n : ℕ) : Set (D n × (X × Y)) := (fun p => (p.1.1,p.2)) ⁻¹' R
  have hR' (n : ℕ) : MeasurableSet (R' n) :=
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd) hR
  have hRMap (n : ℕ) (t : D n) (z : X × Y) : (t,z) ∈ R' n ↔ (t.1,z) ∈ R := Iff.rfl
  have hLocal (n : ℕ) := physical_parametric_sharp_repair_account (R' n) (hR' n)
    x₀ y₀ (σ' n) (π' n) (α' n) (β' n)
    (fun t => by simpa only [σ',α',Kernel.comap_apply] using hσX t.1)
    (fun t => by simpa only [σ',β',Kernel.comap_apply] using hσY t.1)
    (fun t => by simpa only [π',α',Kernel.comap_apply] using hπX t.1)
    (fun t => by simpa only [π',β',Kernel.comap_apply] using hπY t.1)
    (fun t => by simpa only [σ',Kernel.comap_apply,hRMap] using hσ t.1)
    (fun t => by simpa only [π',Kernel.comap_apply,hRMap] using hπ t.1)
  choose C ρ hρFin hCert using hLocal
  let C' (k : ℕ) := physicalKernelPaste D hD j hj hc (fun n => C n k)
  let ρ' := physicalKernelPaste D hD j hj hc ρ
  refine ⟨C',ρ',?_⟩
  intro a
  let t : D (j a) := ⟨a,hc a⟩
  have hρEq : ρ' a = ρ (j a) t := physicalKernelPaste_apply _ _ _ _ _ _ _
  have hCEq (k : ℕ) : C' k a = C (j a) k t := physicalKernelPaste_apply _ _ _ _ _ _ _
  have hFiniteHere : IsFiniteMeasure (ρ' a) := hρEq.symm ▸ IsFiniteKernel.isFiniteMeasure t
  let _ := hFiniteHere
  have he := hCert (j a) t
  exact ⟨hFiniteHere,by simpa only [hρEq,hCEq,t,σ',π',α',β',Kernel.comap_apply,hRMap] using he⟩

end CompleteJointLocalFinite

#print axioms physical_borel_sharp_repair_account
end InvariantsUniversality.Transport.SharpRepair
