module
public import SKCloneActualWindowChoice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical RealInnerProductSpace
namespace SK

theorem clone_window_abs_cont {A : Set (ℝ×ℝ)} : cloneWindowMeasure A ≪ clock2 := by
  unfold cloneWindowMeasure
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s:=A))).smul_left _

/-- The same physical normalized rectangle reads any Hilbert
kernel, including a genuinely retained limiting block. -/
theorem clone_window_inner_integral (D : Kern) {A : Set (ℝ×ℝ)} (hA : MeasurableSet A) :
    inner ℝ (cloneWindowKern hA) D = ∫ x,D x ∂cloneWindowMeasure A := by
  rw [L2.inner_def,cloneWindowMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr measureReal_nonneg),smul_eq_mul]
  have e : (∫ x,inner ℝ ((cloneWindowKern hA : Kern) x) (D x) ∂clock2) =
      ∫ x,cloneWindowFn A x*D x ∂clock2 := by
    apply integral_congr_ae
    filter_upwards [(cloneWindow_mem hA).coeFn_toLp] with x hx
    rw [show (cloneWindowKern hA : Kern) x=cloneWindowFn A x from hx,Real.inner_apply,mul_comm]
  rw [e]
  unfold cloneWindowFn
  have e' (x : ℝ×ℝ) : A.indicator (fun _=>(clock2.real A)⁻¹) x*D x =
      A.indicator (fun y=>(clock2.real A)⁻¹*D y) x := by
    by_cases h : x∈A <;> simp [h]
  simp_rw [e']
  rw [integral_indicator hA,integral_const_mul]

theorem clone_pin_crop_dist {t ε x : ℝ} (hx : x∈clonePinCrop t ε) :
    dist x t≤ε := by
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨by have h := hx.2.trans (min_le_right 1 (t+ε));linarith only [h],
    by have h := (le_max_right 0 (t-ε)).trans hx.1.le;linarith only [h]⟩

def cloneUnitSquare : Set (ℝ×ℝ) := (Icc (0:ℝ) 1) ×ˢ Icc (0:ℝ) 1

theorem clone_pin_rectangle_subset {u v ε : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (hε : 0<ε) : clonePinRectangle u v ε ⊆ cloneUnitSquare := by
  have h1 := clonePin_crop_clock hu hε
  have h2 := clonePin_crop_clock hv hε
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  exact ⟨⟨h1.1.trans hx.1.le,hx.2.trans h1.2.2.2.1⟩,
    ⟨h2.1.trans hy.1.le,hy.2.trans h2.2.2.2.1⟩⟩

theorem clone_pin_rectangle_dist {u v ε : ℝ} {x : ℝ×ℝ} (hx : x∈clonePinRectangle u v ε) :
    dist x (u,v)≤ε := by
  change max (dist x.1 u) (dist x.2 v)≤ε
  exact max_le (clone_pin_crop_dist hx.1) (clone_pin_crop_dist hx.2)

/-- Joint Hilbert tests have the correct one-sided limits at both
endpoints whenever the actual limiting block has a bounded,
continuous physical representative. No continuity of the raw
finite tape observable is assumed. -/
theorem clone_original_window_tendsto {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (D : Kern) (f : ℝ×ℝ→ℝ) (hf : f =ᵐ[clock2] D) (hM : Measurable f)
    (hB : ∀ x∈cloneUnitSquare,|f x|≤1) (hC : ContinuousWithinAt f cloneUnitSquare (u,v)) :
    Tendsto (fun ε : ℝ=>
      inner ℝ (cloneWindowKern (clone_pin_rectangle_meas u v ε)) D)
      (𝓝[>] 0) (𝓝 (f (u,v))) := by
  rw [Metric.tendsto_nhds]
  intro d hd
  have hc := Metric.continuousWithinAt_iff.mp hC (d/2) (by positivity)
  obtain ⟨a,ha,haF⟩ := hc
  filter_upwards [self_mem_nhdsWithin, (mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds ha) : Iio a∈𝓝[>] (0:ℝ))] with ε hε hεa
  change 0<ε at hε
  change ε<a at hεa
  let A := clonePinRectangle u v ε
  have hA := clone_pin_rectangle_meas u v ε
  let ν := cloneWindowMeasure A
  have hprob : IsProbabilityMeasure ν := cloneWindowMeasure_probability (clone_pin_rectangle_mass hu hv hε)
  have hs : ∀ᵐ x ∂ν,x∈A := cloneWindowMeasure_ae hA
  have hi : Integrable f ν := (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable
    (hs.mono (fun x hx=>by rw [Real.norm_eq_abs];exact hB x (clone_pin_rectangle_subset hu hv hε hx)))
  have he : (∫ x,f x ∂ν) - f (u,v) = ∫ x,f x-f (u,v) ∂ν := by
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  have hb₀ : ∀ᵐ x ∂ν, ‖f x-f (u,v)‖≤d/2 := hs.mono (fun x hx=>by
    rw [Real.norm_eq_abs,← Real.dist_eq]
    exact (haF (clone_pin_rectangle_subset hu hv hε hx)
      ((clone_pin_rectangle_dist hx).trans_lt hεa)).le)
  have hb := integral_mono_ae (hi.sub (integrable_const _)).norm (integrable_const (d/2)) hb₀
  rw [integral_const,probReal_univ,one_smul] at hb
  rw [clone_window_inner_integral,
    integral_congr_ae ((clone_window_abs_cont (A:=A)).ae_eq hf.symm),Real.dist_eq,he,← Real.norm_eq_abs]
  exact ((norm_integral_le_integral_norm _).trans hb).trans_lt (by linarith)

end SK
end
end
#print axioms SK.clone_window_inner_integral
#print axioms SK.clone_pin_rectangle_dist
#print axioms SK.clone_original_window_tendsto
