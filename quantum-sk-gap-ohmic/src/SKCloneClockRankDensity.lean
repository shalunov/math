module
public import SKCloneFiniteTauUpper
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

def cloneClockIndicator {s : Set ℝ} (hs : MeasurableSet s) : ClockVector :=
  ((memLp_const (μ:=clock) (p:=2) (1:ℝ)).indicator hs.nullMeasurableSet).toLp _

private theorem clone_rank_rectangle (A : Kern) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    inner ℝ (clockRank (cloneClockIndicator hs) (cloneClockIndicator ht)) A =
      ∫ z in s×ˢt,A z ∂clock2 := by
  have e (s : Set ℝ) (hs : MeasurableSet s) :
      (cloneClockIndicator hs : ℝ→ℝ)=ᵐ[clock] s.indicator (fun _=>1) :=
    ((memLp_const (μ:=clock) (p:=2) (1:ℝ)).indicator hs.nullMeasurableSet).coeFn_toLp
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ:=clock) (ν:=clock)).ae_eq (e s hs)
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ:=clock) (ν:=clock)).ae_eq (e t ht)
  rw [L2.inner_def,← integral_indicator (hs.prod ht)]
  apply integral_congr_ae
  filter_upwards [h₁,h₂,(separated_mem (cloneClockIndicator hs) (cloneClockIndicator ht)).coeFn_toLp]
    with z h₁ h₂ hc
  change cloneClockIndicator hs z.1=s.indicator (fun _=>1) z.1 at h₁
  change cloneClockIndicator ht z.2=t.indicator (fun _=>1) z.2 at h₂
  simp only [Real.inner_apply,clockRank,hc,separableTest,h₁,h₂]
  by_cases h₁ : z.1∈s <;> by_cases h₂ : z.2∈t <;> simp [Set.mem_prod,h₁,h₂]

/-- Product clock tests separate the actual L² kernels, without
    assuming any finite-dimensional replacement of the dynamics. -/
theorem clone_rank_separates_kernel (A : Kern)
    (hA : ∀ u v : ClockVector,inner ℝ (clockRank u v) A=0) : A=0 := by
  have hI : Integrable (fun z=>A z) clock2 := (Lp.memLp A).integrable (by norm_num)
  have box {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
      (∫ z in s×ˢt,A z ∂clock2)=0 :=
    (clone_rank_rectangle A hs ht).symm.trans (hA _ _)
  have hall (E : Set (ℝ×ℝ)) (hE : MeasurableSet E) :
      (∫ z in E,A z ∂clock2)=0 := by
    refine MeasurableSpace.induction_on_inter (C:=fun s _=>∫ z in s,A z ∂clock2=0)
      generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ E hE
    · simp
    · rintro _ ⟨s,hs,t,ht,rfl⟩
      exact box hs ht
    · intro E hE he
      have hu : (∫ z,A z ∂clock2)=0 := by
        simpa only [Set.univ_prod_univ,setIntegral_univ] using box MeasurableSet.univ MeasurableSet.univ
      rw [setIntegral_compl hE hI,hu,he,sub_zero]
    · intro E hD hE h0
      rw [integral_iUnion hE hD hI.integrableOn]
      simp [h0]
  apply Lp.ext
  have h := Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hI (fun s hs _=>hall s hs)
  exact h.trans (Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=clock2)).symm

/-- Finite sums of separated original clock ranks are dense in
    the exact strong Hilbert space of two-clock kernels. -/
theorem clone_clock_rank_span_dense :
    (Submodule.span ℝ {A : Kern | ∃ u v : ClockVector,A=clockRank u v}).topologicalClosure=⊤ := by
  let S := Submodule.span ℝ {A : Kern | ∃ u v : ClockVector,A=clockRank u v}
  have hp : S.topologicalClosure.HasOrthogonalProjection := by infer_instance
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro A hA
  apply clone_rank_separates_kernel
  intro u v
  exact Submodule.inner_right_of_mem_orthogonal
    (show clockRank u v ∈ S.topologicalClosure from subset_closure (Submodule.subset_span ⟨u,v,rfl⟩))
    hA

end SK
end
end
#print axioms SK.clone_rank_separates_kernel
#print axioms SK.clone_clock_rank_span_dense
