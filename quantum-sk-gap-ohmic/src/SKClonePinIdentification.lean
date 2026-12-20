module
public import SKCloneRetainedPin
public import SKCloneReflectPhysicalPins

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction RealInnerProductSpace
namespace SK

theorem clone_retained_original_norm {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ j : ℕ×ℕ,‖x.1 j‖≤1 := by
  apply ae_all_iff.mpr
  intro j
  let F : Set CloneRetained := {x | ‖x.1 j‖≤1}
  have hc : Continuous (fun x : CloneRetained=>x.1 j) := (continuous_apply j).comp continuous_fst
  have hF : IsClosed F := isClosed_le hc.norm continuous_const
  have hμ (m : ℕ) : (cloneRetainedLaw hΓ hβ 0 0 (i m) : Measure CloneRetained) F=1 := by
    unfold cloneRetainedLaw
    change (((cloneOriginalInfiniteKernel hΓ hβ 0 0) ∘ₘ disorder (N m)).map
      (cloneRetainedActual β (i m))) F=1
    rw [Measure.map_apply (clone_retained_actual_meas β (i m)) hF.measurableSet]
    have e : cloneRetainedActual β (i m) ⁻¹' F=Set.univ := Set.eq_univ_of_forall
      (fun p=>cross_unit β (p j.1) (p j.2))
    rw [e,measure_univ]
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hF
  simp_rw [hμ] at he
  rw [limsup_const] at he
  exact (mem_ae_iff_prob_eq_one hF.measurableSet).mpr
    (le_antisymm (prob_le_one) he)

theorem clone_static_block_constant {β : ℝ} (hβ : 0<β) {D : Kern}
    (hD : D=cloneStaticProjection hβ D) :
    (fun _ : ℝ×ℝ=>inner ℝ (probeMark hβ 0) D) =ᵐ[clock2] D := by
  set s := inner ℝ (probeMark hβ 0) D
  have he : D=s • probeMark hβ 0 := hD
  have e : probeMark hβ 0 =ᵐ[clock2] (fun _ : ℝ×ℝ=>(1:ℝ)) := by
    filter_upwards [(osc_mem hβ 0).coeFn_toLp] with y hy
    change (osc_mem hβ 0).toLp _ y=1
    rw [hy]
    simp [oscillator,thermal_zero]
  rw [he]
  filter_upwards [Lp.coeFn_smul s (probeMark hβ 0),e] with y hy h1
  rw [hy]
  change s = s*(probeMark hβ 0 : Kern) y
  rw [h1,mul_one]

theorem clone_retained_offdiag_pins {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    {j l : ℕ} (hj : j≠l) {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),
      Tendsto (fun k=>cloneWindowValue u v k (x.1 (j,l))) atTop
        (𝓝 (cloneRetainedPin u v (x.1 (j,l)))) ∧
      cloneRetainedPin u v (x.1 (j,l))=inner ℝ (probeMark hβ 0) (x.1 (j,l)) := by
  filter_upwards [clone_retained_original_norm hΓ hβ N i hρ,
    clone_retained_original_static hΓ hβ N hN i ρ hρ] with x hx hD
  let D := x.1 (j,l)
  let c := inner ℝ (probeMark hβ 0) D
  have hc : |c|≤1 := (abs_real_inner_le_norm ..).trans
    (mul_le_one₀ (probe_cap hβ 0) (norm_nonneg _) (hx (j,l)))
  exact clone_representative_pin hu hv D (fun _=>c)
    (clone_static_block_constant hβ (hD j l hj)) measurable_const
    (fun _ _=>hc) continuousWithinAt_const

def cloneRetainedPhysicalPin (β s t : ℝ) (D : Kern) : ℝ :=
  cloneRetainedPin (s/β) (t/β) D

theorem clone_retained_physical_pin_meas (β s t : ℝ) : Measurable (cloneRetainedPhysicalPin β s t) :=
  clone_retained_pin_meas (s/β) (t/β)

theorem clone_physical_pin_KMS {Γ β s t : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (hs : s∈Icc (0:ℝ) β) (ht : t∈Icc (0:ℝ) β)
    {z : GridSpace β} {μ : Measure ℝ} {D : Kern}
    (hD : unitProfile Γ hβ z =ᵐ[clock2] D) (hf : FoldedLaw β (profile Γ hβ z) μ) :
    cloneRetainedPhysicalPin β s t D=profile Γ hβ z |s-t| := by
  have hu := clone_reflected_unit_clock hβ hs
  have hv := clone_reflected_unit_clock hβ ht
  have he := (clone_representative_pin hu hv D (unitProfile Γ hβ z) hD
    (unit_cont hΓ hβ z).measurable (fun _ hx=>clone_folded_profile_bound hβ hf hx)
    (unit_cont hΓ hβ z).continuousAt.continuousWithinAt).2
  simpa only [cloneRetainedPhysicalPin,unitProfile,limitQ,mul_div_cancel₀ _ hβ.ne'] using he

/-- For a common retained diagonal, the physical pin depends only
on the circular time separation. The assertion concerns the same
retained marginal even when other labels are observed. -/
theorem clone_same_diagonal_folded_pins {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k)) (j : ℕ)
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    {s t u v : ℝ} (hs : s∈Icc (0:ℝ) β) (ht : t∈Icc (0:ℝ) β)
    (hu : u∈Icc (0:ℝ) β) (hv : v∈Icc (0:ℝ) β)
    (hLag : |s-t|=|u-v| ∨ |s-t|=β-|u-v|) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),
      cloneRetainedPhysicalPin β s t (x.1 (j,j)) =
        cloneRetainedPhysicalPin β u v (x.1 (j,j)) := by
  obtain ⟨η,f,hmap,hm,he⟩ := r102_retained_original_kms hΓ hβ N hN i j hρ
  have hmap' := congrArg (fun q : ProbabilityMeasure CloneRetained=>(q:Measure CloneRetained)) hmap
  have hc : Measurable (fun x : CloneRetained=>x.1 (j,j)) :=
    ((continuous_apply (j,j)).comp (continuous_fst : Continuous (Prod.fst : CloneRetained→_))).measurable
  let P : CloneRetained→Prop := fun x=>cloneRetainedPhysicalPin β s t (x.1 (j,j)) =
    cloneRetainedPhysicalPin β u v (x.1 (j,j))
  have hP : MeasurableSet {x | P x} :=
    measurableSet_eq_fun ((clone_retained_physical_pin_meas β s t).comp hc)
      ((clone_retained_physical_pin_meas β u v).comp hc)
  change ∀ᵐ x ∂(ρ : Measure CloneRetained),P x
  rw [← hmap']
  change ∀ᵐ x ∂((η : Measure (R102RetainedGrid β)).map Prod.fst),P x
  apply (ae_map_iff measurable_fst.aemeasurable hP).mpr
  filter_upwards [he] with x hx
  unfold P
  rw [clone_physical_pin_KMS hΓ hβ hs ht hx.1 hx.2.1,
    clone_physical_pin_KMS hΓ hβ hu hv hx.1 hx.2.1]
  rcases hLag with h|h
  · rw [h]
  · rw [h]
    have hτ : |u-v|∈Icc (0:ℝ) β := ⟨abs_nonneg _,abs_sub_le_iff.mpr
      ⟨by linarith only [hu.2,hv.1],by linarith only [hu.1,hv.2]⟩⟩
    exact clone_folded_profile_symm hβ hx.2.1 hτ

end SK
end
end
#print axioms SK.clone_retained_original_norm
#print axioms SK.clone_retained_offdiag_pins
#print axioms SK.clone_same_diagonal_folded_pins
