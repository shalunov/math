module
public import SKCloneMarkedRetainedWindow
public import SKCloneOriginalSimultaneousReflection

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction RealInnerProductSpace
namespace SK

set_option maxHeartbeats 800000
variable {I R : Type} [Fintype I] [Fintype R]

/-- Every diagonal is represented on its own physical clock, while
every distinct-replica block on the very same retained law is static.
A corrected or separately sampled optimizer is not an input here. -/
structure R102MarkedRetainedClock {β : ℝ} (hβ : 0<β) (x : CloneRetained)
    (H : ℕ→ℝ→ℝ) : Prop where
  diagonal : ∀ j, (fun v : ℝ×ℝ=>H j |β*v.1-β*v.2|) =ᵐ[clock2] x.1 (j,j)
  continuous : ∀ j, Continuous (H j)
  bound : ∀ j t, t∈Icc 0 β → |H j t|≤1
  fold : ∀ j t, t∈Icc 0 β → H j (β-t)=H j t
  offdiagonal : ∀ j l, j≠l → x.1 (j,l)=cloneStaticProjection hβ (x.1 (j,l))

theorem r102_retained_marked_norm {Γ β a : ℝ} {K : Kern}
    (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (i : ∀ k,Fin (N k)) {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ a K (i k)) atTop (𝓝 ρ)) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ j : ℕ×ℕ,‖x.1 j‖≤1 := by
  apply ae_all_iff.mpr
  intro j
  let F : Set CloneRetained := {x | ‖x.1 j‖≤1}
  have hc : Continuous (fun x : CloneRetained=>x.1 j) := (continuous_apply j).comp continuous_fst
  have hF : IsClosed F := isClosed_le hc.norm continuous_const
  have hμ (m : ℕ) : (cloneRetainedLaw hΓ hβ a K (i m) : Measure CloneRetained) F=1 := by
    unfold cloneRetainedLaw
    change (((cloneOriginalInfiniteKernel hΓ hβ a K) ∘ₘ disorder (N m)).map
      (cloneRetainedActual β (i m))) F=1
    rw [Measure.map_apply (clone_retained_actual_meas β (i m)) hF.measurableSet]
    have e : cloneRetainedActual β (i m) ⁻¹' F=Set.univ := Set.eq_univ_of_forall
      (fun p=>cross_unit β (p j.1) (p j.2))
    rw [e,measure_univ]
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hF
  simp_rw [hμ] at he
  rw [limsup_const] at he
  exact (mem_ae_iff_prob_eq_one hF.measurableSet).mpr (le_antisymm prob_le_one he)

theorem r102_marked_arbitrary_window_pin {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (D : Kern) (f : ℝ×ℝ→ℝ) (hf : f =ᵐ[clock2] D) (hM : Continuous f)
    (hB : ∀ x∈cloneUnitSquare,|f x|≤1) :
    Tendsto (fun m=>cloneClip (inner ℝ (cloneWindowKern
      (clone_pin_rectangle_meas u v (r102MarkedWidth m))) D)) atTop (𝓝 (cloneRetainedPin u v D)) ∧
      cloneRetainedPin u v D=f (u,v) := by
  have hp := (clone_representative_pin hu hv D f hf hM.measurable hB
    hM.continuousAt.continuousWithinAt).2
  refine ⟨?_,hp⟩
  rw [hp]
  have h' := (clone_original_window_tendsto hu hv D f hf hM.measurable hB
    hM.continuousAt.continuousWithinAt).comp r102_marked_width_tendsto
  simpa only [Function.comp_def,clone_clip_eq (hB (u,v) ⟨hu,hv⟩)] using
    clone_clip_cont.continuousAt.tendsto.comp h'

theorem r102_unit_clock_abs_lag {β : ℝ} (hβ : 0<β) {v : ℝ×ℝ} (hv : v∈cloneUnitSquare) :
    |β*v.1-β*v.2|∈Icc 0 β := by
  have hL (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : β*s∈Icc (0:ℝ) β :=
    ⟨mul_nonneg hβ.le hs.1,(mul_le_mul_of_nonneg_left hs.2 hβ.le).trans_eq (mul_one _)⟩
  have a := hL v.1 hv.1
  have b := hL v.2 hv.2
  exact ⟨abs_nonneg _,abs_sub_le_iff.mpr
    ⟨by linarith only [a.2,b.1],by linarith only [a.1,b.2]⟩⟩

def r102MarkedClockPair {β : ℝ} (hβ : 0<β) (x : CloneRetained) (H : ℕ→ℝ→ℝ)
    (j l : ℕ) (v : ℝ×ℝ) : ℝ :=
  if j=l then H j |β*v.1-β*v.2| else inner ℝ (probeMark hβ 0) (x.1 (j,l))

theorem r102_marked_clock_pair_representative {β : ℝ} (hβ : 0<β) {x : CloneRetained}
    {H : ℕ→ℝ→ℝ} (h : R102MarkedRetainedClock hβ x H) (hn : ∀ j : ℕ×ℕ, ‖x.1 j‖≤1) (j l : ℕ) :
    (r102MarkedClockPair hβ x H j l =ᵐ[clock2] x.1 (j,l)) ∧
    Continuous (r102MarkedClockPair hβ x H j l) ∧
    (∀ v∈cloneUnitSquare, |r102MarkedClockPair hβ x H j l v|≤1) := by
  by_cases he : j=l
  · subst l
    have hr : r102MarkedClockPair hβ x H j j = (fun v : ℝ×ℝ=>H j |β*v.1-β*v.2|) := by
      funext v
      simp only [r102MarkedClockPair,if_true]
    rw [hr]
    exact ⟨h.diagonal j,(h.continuous j).comp
      (((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).abs),
      fun v hv=>h.bound j _ (r102_unit_clock_abs_lag hβ hv)⟩
  · have hr : r102MarkedClockPair hβ x H j l = (fun _ : ℝ×ℝ=>inner ℝ (probeMark hβ 0) (x.1 (j,l))) := by
      funext v
      simp only [r102MarkedClockPair,if_neg he]
    rw [hr]
    exact ⟨clone_static_block_constant hβ (h.offdiagonal j l he),continuous_const,
      fun _ _=>(abs_real_inner_le_norm ..).trans
        (mul_le_one₀ (probe_cap hβ 0) (norm_nonneg _) (hn (j,l)))⟩

theorem r102_marked_clock_physical_pin {β : ℝ} (hβ : 0<β) {x : CloneRetained}
    {H : ℕ→ℝ→ℝ} (h : R102MarkedRetainedClock hβ x H) (hn : ∀ j : ℕ×ℕ, ‖x.1 j‖≤1)
    (j l : ℕ) {s t : ℝ} (hs : s∈Icc 0 β) (ht : t∈Icc 0 β) :
    cloneRetainedPhysicalPin β s t (x.1 (j,l)) =
      if j=l then H j |s-t| else inner ℝ (probeMark hβ 0) (x.1 (j,l)) := by
  obtain ⟨ha,hc,hb⟩ := r102_marked_clock_pair_representative hβ h hn j l
  have he := (r102_marked_arbitrary_window_pin (clone_reflected_unit_clock hβ hs)
    (clone_reflected_unit_clock hβ ht) _ _ ha hc hb).2
  simpa only [cloneRetainedPhysicalPin,r102MarkedClockPair,mul_div_cancel₀ _ hβ.ne'] using he

theorem r102_marked_reflection_window_tendsto {β : ℝ} (hβ : 0<β) {x : CloneRetained}
    {H : ℕ→ℝ→ℝ} (h : R102MarkedRetainedClock hβ x H) (hn : ∀ j : ℕ×ℕ, ‖x.1 j‖≤1)
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) :
    Tendsto (fun m=>cloneWindowRetainedVector (cloneReflectWindowMark β (r102MarkedWidth m) u r)
        (cloneReflectLabels r₀ r) x) atTop (𝓝 (cloneRetainedReflectVals β u r₀ r x)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  have hkl := clone_reflected_pin_clock hβ.le hu r k
  obtain ⟨ha,hc,hb⟩ := r102_marked_clock_pair_representative hβ h hn (r₀ (r k.2.1)) (r₀ (r k.2.2))
  exact (r102_marked_arbitrary_window_pin (clone_reflected_unit_clock hβ hkl.1)
     (clone_reflected_unit_clock hβ hkl.2) _ _ ha hc hb).1

theorem r102_marked_reflection_panel_agrees {β : ℝ} (hβ : 0<β) {x : CloneRetained}
    {H : ℕ→ℝ→ℝ} (h : R102MarkedRetainedClock hβ x H) (hn : ∀ j : ℕ×ℕ, ‖x.1 j‖≤1)
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) :
    ∀ s : CloneReflectSide,∀ j : I×I,cloneRetainedReflectVals β u r₀ r x (s,j) =
        cloneRetainedReflectVals β u r₀ r x (.cross,j) := by
  intro s j
  have hp := clone_reflected_pin_clock hβ.le hu r (s,j)
  have hq := clone_reflected_pin_clock hβ.le hu r (.cross,j)
  simp only [cloneRetainedReflectVals,cloneReflectLabels]
  rw [r102_marked_clock_physical_pin hβ h hn _ _ hp.1 hp.2,
      r102_marked_clock_physical_pin hβ h hn _ _ hq.1 hq.2]
  split_ifs with hj
  · have he := clone_physical_three_lags hβ.le hu r j (r₀.injective hj) s
    rcases he with he|he
    · rw [he]
    · rw [he]
      exact h.fold _ _ ⟨abs_nonneg _,abs_sub_le_iff.mpr
        ⟨by linarith only [hq.1.2,hq.2.1],by linarith only [hq.1.1,hq.2.2]⟩⟩
  · rfl

/-- Conditional reflected positivity on the genuine SAME marked
thermodynamic array. The volume limit is taken before the pin
windows shrink. No unmarked law or independently sampled clone
array is used. -/
theorem r102_actual_marked_retained_conditional_reflection {Γ β a : ℝ} {K : Kern}
    (hΓ : 0≤Γ) (hβ : 0<β) (hRP : R102MarkedFiniteHalfReflection Γ β a K)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ a K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂(ρ : Measure CloneRetained),R102MarkedRetainedClock hβ x (H x))
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) (b : I→ℝ) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),0≤reflectPanelQuad b
      (fun j=>cloneRetainedReflectVals β u r₀ r x (.cross,j)) := by
  let C := (cloneReflectMass b)^3
  let F (m : ℕ) := cloneReflectRetainedBCF β (r102MarkedWidth m) u r₀ r b
  let G := cloneRetainedReflectVals β u r₀ r
  let A x := cloneReflectTest b (G x)
  have hn := r102_retained_marked_norm hΓ hβ N i hρ
  have ht : Tendsto (fun m=>∫ x,F m x ∂(ρ : Measure CloneRetained))
      atTop (𝓝 (∫ x,A x ∂(ρ : Measure CloneRetained))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>C)
    · exact Eventually.of_forall (fun m=>(F m).continuous.measurable.aestronglyMeasurable)
    · exact Eventually.of_forall (fun m=>ae_of_all _ (fun x=>by
        rw [Real.norm_eq_abs]
        exact clone_reflect_test_cap b _ (fun _=>clone_clip_abs _)))
    · exact integrable_const _
    · filter_upwards [hClock,hn] with x hx hz
      exact (clone_reflect_test_cont b).continuousAt.tendsto.comp
        (r102_marked_reflection_window_tendsto hβ hx hz u hu r₀ r)
  have hz := r102_marked_error_tendsto Γ β a K
  have hL : Tendsto (fun m=>-(4*r102MarkedPinError Γ β a K m*C*
      (Fintype.card (CloneReflectLeg I):ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,neg_zero] using
      (((hz.const_mul 4).mul_const C).mul_const (Fintype.card (CloneReflectLeg I):ℝ)).neg
  have hp : 0≤∫ x,A x ∂(ρ : Measure CloneRetained) :=
    le_of_tendsto_of_tendsto' hL ht (fun m=>
      r102_marked_retained_reflection_window_lower hΓ hβ hRP m N hN i hρ u hu r₀ r b)
  have he : ∀ᵐ x ∂(ρ : Measure CloneRetained),∀ s : CloneReflectSide,∀ j : I×I,
      G x (s,j)=G x (.cross,j) := by
    filter_upwards [hClock,hn] with x hx hz
    exact r102_marked_reflection_panel_agrees hβ hx hz u hu r₀ r
  exact clone_reflect_joint_witness_ae b G (clone_retained_reflect_vals_meas β u r₀ r)
    (clone_retained_reflect_vals_cap β u r₀ r) he hp

end SK
end
end
#print axioms SK.r102_retained_marked_norm
#print axioms SK.r102_marked_arbitrary_window_pin
#print axioms SK.r102_marked_clock_physical_pin
#print axioms SK.r102_actual_marked_retained_conditional_reflection
