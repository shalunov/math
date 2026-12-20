module
public import SKCloneMarkedWindowLower

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK
set_option maxHeartbeats 800000
variable {I R : Type} [Fintype I] [Fintype R]

theorem r102_marked_retained_reflection_actual_lower {n : ℕ} {Γ β a : ℝ} {K : Kern}
    (hΓ : 0≤Γ) (hβ : 0<β) (hRP : R102MarkedFiniteHalfReflection Γ β a K)
    (m : ℕ) (z : Fin n)
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) (b : I→ℝ) :
    let C := (cloneReflectMass b)^3;
    let J := Fintype.card (CloneReflectLeg I);
    -(4*r102MarkedPinError Γ β a K m*C*J+4*C*J*Real.exp (1-(n:ℝ))) ≤
      (∫ x,cloneReflectRetainedBCF β (r102MarkedWidth m) u r₀ r b x ∂
        (cloneRetainedLaw hΓ hβ a K z : Measure CloneRetained)) := by
  intro C J
  have hw := r102_marked_width_pos m
  let E := cloneReflectPhysicalEntry hβ hw u hu r
  let V (j : CloneReflectLeg I) := cloneReflectedPin β u r j
  let F (p : R→History n) := cloneReflectTest b (fun x=>clonePanelSmooth (E x) p)
  let μ := fun g : Sample n=>Measure.pi (fun _ : R=>clonePanelMarked Γ β a K g)
  let κ : Kernel (Sample n) (R→History n) :=
    ⟨μ,clone_site_actual_product_measure_meas hΓ hβ a K⟩
  let f (g : Sample n) := ∫ p,F p ∂κ g
  have hB (p : R→History n) : |F p|≤C := by
    apply clone_reflect_test_cap
    intro j
    have := (E j).κ_probability
    exact clone_pin_smear_cap (E j).κ (p (E j).r₁) (p (E j).r₂)
  have hf : Tame F :=
    ⟨(clone_reflect_test_cont b).measurable.comp
      (measurable_pi_lambda _ (fun j=>clonePanelSmooth_meas (n:=n) (E j))),C,hB⟩
  have hi : Integrable f (disorder n) := by
    refine Integrable.of_bound (hf.1.stronglyMeasurable.integral_kernel (κ:=κ)).aestronglyMeasurable C ?_
    filter_upwards with g
    have hP : IsProbabilityMeasure (clonePanelMarked Γ β a K g) :=
      clone_panel_marked_probability hΓ hβ a K g
    have hp : IsProbabilityMeasure (κ g) := by change IsProbabilityMeasure (μ g); unfold μ; infer_instance
    change ‖∫ p,F p ∂κ g‖≤C
    refine (norm_integral_le_integral_norm _).trans ?_
    have e := integral_mono (tame_int (μ:=κ g) hf).norm (integrable_const C)
      (fun p=>by rw [Real.norm_eq_abs];exact hB p)
    simpa only [integral_const,probReal_univ,one_smul] using e
  have heq : (∫ x,cloneReflectRetainedBCF β (r102MarkedWidth m) u r₀ r b x ∂
      (cloneRetainedLaw hΓ hβ a K z : Measure CloneRetained)) = ∫ g,f g ∂disorder n := by
    unfold cloneReflectRetainedBCF
    have hm j := clone_reflected_pin_clock hβ.le hu r j
    exact clone_window_test_actual_integral (a:=a) K hΓ hβ z r₀ (fun j : CloneReflectLeg I=>r j.2.1)
      (fun j=>r j.2.2) (fun j=>(V j).1/β) (fun j=>(V j).2/β)
      (fun j=>clone_reflected_unit_clock hβ (hm j).1) (fun j=>clone_reflected_unit_clock hβ (hm j).2)
      hw (cloneReflectTest b) (clone_reflect_test_cont b) C (clone_reflect_test_cap b)
  rw [heq]
  let floor : ℝ := -(4*r102MarkedPinError Γ β a K m*C*J+4*C*J*Real.exp (1-(n:ℝ)))
  have hI := integral_mono (integrable_const floor) hi (fun g=>by
    change floor≤∫ p,F p ∂μ g
    unfold μ
    exact r102_marked_reflect_pins_smoothed_lower hΓ hβ hRP (Fin.pos z) m u hu r b g)
  simpa only [integral_const,probReal_univ,one_smul,floor] using hI

/-- Physical simultaneous reflection has a quantitative nonnegative
limit up to the chosen window width; no pin convergence argument is
hidden in this step. Disorder uses the exact original same sample. -/
theorem r102_marked_retained_reflection_window_lower {Γ β a : ℝ} {K : Kern}
    (hΓ : 0≤Γ) (hβ : 0<β) (hRP : R102MarkedFiniteHalfReflection Γ β a K) (m : ℕ)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ a K (i k)) atTop (𝓝 ρ))
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) (b : I→ℝ) :
    -(4*r102MarkedPinError Γ β a K m*(cloneReflectMass b)^3*
      Fintype.card (CloneReflectLeg I)) ≤
      ∫ x,cloneReflectRetainedBCF β (r102MarkedWidth m) u r₀ r b x ∂(ρ : Measure CloneRetained) := by
  let C := 4*(cloneReflectMass b)^3*(Fintype.card (CloneReflectLeg I):ℝ)
  let B := 4*r102MarkedPinError Γ β a K m*(cloneReflectMass b)^3*
    (Fintype.card (CloneReflectLeg I):ℝ)
  let F := cloneReflectRetainedBCF β (r102MarkedWidth m) u r₀ r b
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ F
  have hn : Tendsto (fun k : ℕ=>(N k:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN
  have hNeg : Tendsto (fun m=>1-(N m:ℝ)) atTop atBot :=
    tendsto_atBot.2 (fun a=>(hn.eventually (eventually_ge_atTop (1-a))).mono
      (fun m hm=>by change 1-(N m:ℝ)≤a;linarith only [hm]))
  have hExp : Tendsto (fun m=>Real.exp (1-(N m:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hNeg
  have hl : Tendsto (fun m=>-(B+C*Real.exp (1-(N m:ℝ)))) atTop (𝓝 (-B)) := by
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds.add (hExp.const_mul C)).neg
  exact le_of_tendsto_of_tendsto' hl hF
    (fun k=>r102_marked_retained_reflection_actual_lower hΓ hβ hRP m (i k) u hu r₀ r b)

theorem r102_marked_width_tendsto : Tendsto r102MarkedWidth atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall r102_marked_width_pos⟩
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.2
  intro b
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (-b/2))] with m hm
  linarith only [hm]

theorem r102_marked_error_tendsto (Γ β a : ℝ) (K : Kern) :
    Tendsto (r102MarkedPinError Γ β a K) atTop (𝓝 0) := by
  change Tendsto (fun m=>r102MarkedPinError Γ β a K m) atTop (𝓝 0)
  simpa only [r102MarkedPinError,mul_zero] using
    ((tendsto_nhdsWithin_iff.mp clone_pin_width_tendsto).1.const_mul
      (2*(‖K‖+|a|)+2*Γ*β+1))

end SK
end
end
#print axioms SK.r102_marked_retained_reflection_actual_lower
#print axioms SK.r102_marked_retained_reflection_window_lower
#print axioms SK.r102_marked_width_tendsto
#print axioms SK.r102_marked_error_tendsto
