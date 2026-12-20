module
public import SKCloneReflectWindowLower

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

variable {I R : Type} [Fintype I] [Fintype R]

abbrev CloneReflectLeg (I : Type) := CloneReflectSide×(I×I)

def cloneReflectWindowMark (β w : ℝ) (u : I→ℝ) (r : I→R) (j : CloneReflectLeg I) : Kern :=
  cloneWindowKern (clone_pin_rectangle_meas ((cloneReflectedPin β u r j).1/β)
    ((cloneReflectedPin β u r j).2/β) w)

def cloneReflectLabels (r₀ : R ↪ ℕ) (r : I→R) (j : CloneReflectLeg I) : ℕ×ℕ :=
  (r₀ (r j.2.1),r₀ (r j.2.2))

def cloneReflectRetainedBCF (β w : ℝ) (u : I→ℝ) (r₀ : R ↪ ℕ) (r : I→R)
    (b : I→ℝ) : CloneRetained→ᵇℝ :=
  cloneWindowRetainedTest (cloneReflectWindowMark β w u r) (cloneReflectLabels r₀ r) (cloneReflectTest b)
    (clone_reflect_test_cont b) ((cloneReflectMass b)^3) (clone_reflect_test_cap b)

theorem clone_retained_reflection_actual_lower {n : ℕ} {Γ β w : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (hw : 0<w) (z : Fin n)
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) (b : I→ℝ) :
    let K := (cloneReflectMass b)^3;
    let J := Fintype.card (CloneReflectLeg I);
    -(4*w*cloneReflectWindowCost Γ β*K*J+4*K*J*Real.exp (1-(n:ℝ)*w)) ≤
      (∫ x,cloneReflectRetainedBCF β w u r₀ r b x ∂
        (cloneRetainedLaw hΓ hβ 0 0 z : Measure CloneRetained)) := by
  intro K J
  let E := cloneReflectPhysicalEntry hβ hw u hu r
  let V (j : CloneReflectLeg I) := cloneReflectedPin β u r j
  let F (p : R→History n) := cloneReflectTest b (fun x=>clonePanelSmooth (E x) p)
  let μ := fun g : Sample n=>Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 0 g)
  let κ : Kernel (Sample n) (R→History n) :=
    ⟨μ,clone_site_actual_product_measure_meas hΓ hβ 0 0⟩
  let f (g : Sample n) := ∫ p,F p ∂κ g
  have hB (p : R→History n) : |F p|≤K := by
    apply clone_reflect_test_cap
    intro j
    have := (E j).κ_probability
    exact clone_pin_smear_cap (E j).κ (p (E j).r₁) (p (E j).r₂)
  have hf : Tame F :=
    ⟨(clone_reflect_test_cont b).measurable.comp
      (measurable_pi_lambda _ (fun j=>clonePanelSmooth_meas (n:=n) (E j))),K,hB⟩
  have hi : Integrable f (disorder n) := by
    refine Integrable.of_bound (hf.1.stronglyMeasurable.integral_kernel (κ:=κ)).aestronglyMeasurable K ?_
    filter_upwards with g
    have hP : IsProbabilityMeasure (clonePanelMarked Γ β 0 0 g) :=
      clone_panel_marked_probability hΓ hβ 0 0 g
    have hp : IsProbabilityMeasure (κ g) := by change IsProbabilityMeasure (μ g); unfold μ; infer_instance
    change ‖∫ p,F p ∂κ g‖≤K
    refine (norm_integral_le_integral_norm _).trans ?_
    have e := integral_mono (tame_int (μ:=κ g) hf).norm (integrable_const K)
      (fun p=>by rw [Real.norm_eq_abs];exact hB p)
    simpa only [integral_const,probReal_univ,one_smul] using e
  have heq : (∫ x,cloneReflectRetainedBCF β w u r₀ r b x ∂
      (cloneRetainedLaw hΓ hβ 0 0 z : Measure CloneRetained)) = ∫ g,f g ∂disorder n := by
    unfold cloneReflectRetainedBCF
    have hm j := clone_reflected_pin_clock hβ.le hu r j
    exact clone_window_test_actual_integral (a:=0) 0 hΓ hβ z r₀ (fun j : CloneReflectLeg I=>r j.2.1)
      (fun j=>r j.2.2) (fun j=>(V j).1/β) (fun j=>(V j).2/β)
      (fun j=>clone_reflected_unit_clock hβ (hm j).1) (fun j=>clone_reflected_unit_clock hβ (hm j).2)
      hw (cloneReflectTest b) (clone_reflect_test_cont b) K (clone_reflect_test_cap b)
  rw [heq]
  let a : ℝ := -(4*w*cloneReflectWindowCost Γ β*K*J+4*K*J*Real.exp (1-(n:ℝ)*w))
  have hI := integral_mono (integrable_const a) hi (fun g=>by
    change a≤∫ p,F p ∂μ g
    unfold μ
    simp_rw [clone_marked_zero_exact hΓ hβ g]
    exact clone_reflect_pins_smoothed_lower hΓ hβ (Fin.pos z) hw u hu r b g)
  simpa only [integral_const,probReal_univ,one_smul,a] using hI

/-- Physical simultaneous reflection has a quantitative nonnegative
limit up to the chosen window width; no pin convergence argument is
hidden in this step. Disorder uses the exact original same sample. -/
theorem clone_retained_reflection_window_lower {Γ β w : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (hw : 0<w)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    (u : I→ℝ) (hu : ∀ j,u j∈Icc 0 (β/2)) (r₀ : R ↪ ℕ) (r : I→R) (b : I→ℝ) :
    -(4*w*cloneReflectWindowCost Γ β*(cloneReflectMass b)^3*
      Fintype.card (CloneReflectLeg I)) ≤
      ∫ x,cloneReflectRetainedBCF β w u r₀ r b x ∂(ρ : Measure CloneRetained) := by
  let C := 4*(cloneReflectMass b)^3*(Fintype.card (CloneReflectLeg I):ℝ)
  let B := 4*w*cloneReflectWindowCost Γ β*(cloneReflectMass b)^3*
    (Fintype.card (CloneReflectLeg I):ℝ)
  let F := cloneReflectRetainedBCF β w u r₀ r b
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hρ F
  have hn : Tendsto (fun m : ℕ=>(N m:ℝ)*w) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hw ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN)
  have hNeg : Tendsto (fun m=>1-(N m:ℝ)*w) atTop atBot :=
    tendsto_atBot.2 (fun a=>(hn.eventually (eventually_ge_atTop (1-a))).mono
      (fun m hm=>by change 1-((N m:ℝ)*w)≤a;linarith only [hm]))
  have hExp : Tendsto (fun m=>Real.exp (1-(N m:ℝ)*w)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hNeg
  have hl : Tendsto (fun m=>-(B+C*Real.exp (1-(N m:ℝ)*w))) atTop (𝓝 (-B)) := by
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds.add (hExp.const_mul C)).neg
  exact le_of_tendsto_of_tendsto' hl hF
    (fun m=>clone_retained_reflection_actual_lower hΓ hβ hw (i m) u hu r₀ r b)

end SK
end
end
#print axioms SK.clone_retained_reflection_actual_lower
#print axioms SK.clone_retained_reflection_window_lower
