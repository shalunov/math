module
public import SKCloneRetainedWindowTest
public import SKR102RetainedOriginalKMSPublic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory
open scoped ENNReal NNReal Classical RealInnerProductSpace BoundedContinuousFunction
namespace SK

def clonePinWidth (k : ℕ) : ℝ := ((k:ℝ)+1)⁻¹

theorem clone_pin_width_pos (k : ℕ) : 0<clonePinWidth k := by
  unfold clonePinWidth
  positivity

theorem clone_pin_width_tendsto : Tendsto clonePinWidth atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall clone_pin_width_pos⟩
  have ht := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))
  change Tendsto (fun k : ℕ=>((k:ℝ)+1)⁻¹) atTop (𝓝 0)
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using ht

def cloneWindowValue (u v : ℝ) (k : ℕ) (D : Kern) : ℝ :=
  cloneClip (inner ℝ (cloneWindowKern (clone_pin_rectangle_meas u v (clonePinWidth k))) D)

theorem clone_window_value_cont (u v : ℝ) (k : ℕ) :
    Continuous (cloneWindowValue u v k) := by
  unfold cloneWindowValue
  exact clone_clip_cont.comp
    ((continuous_const : Continuous (fun _ : Kern=>cloneWindowKern
      (clone_pin_rectangle_meas u v (clonePinWidth k)))).inner
        (continuous_id : Continuous (id : Kern→Kern)))

def cloneRetainedPin (u v : ℝ) (D : Kern) : ℝ :=
  cloneClip (limsup (fun k=>(cloneWindowValue u v k D : EReal)) atTop).toReal

theorem clone_retained_pin_meas (u v : ℝ) : Measurable (cloneRetainedPin u v) := by
  change Measurable (fun D : Kern=>cloneClip
    (limsup (fun k=>(cloneWindowValue u v k D : EReal)) atTop).toReal)
  simp_rw [limsup_eq_iInf_iSup_of_nat']
  exact clone_clip_cont.measurable.comp (measurable_ereal_toReal.comp
    (Measurable.iInf (fun m=>Measurable.iSup (fun k=>measurable_coe_real_ereal.comp
      (clone_window_value_cont u v (k+m)).measurable))))

theorem clone_representative_pin {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1)
    (D : Kern) (f : ℝ×ℝ→ℝ) (hf : f =ᵐ[clock2] D) (hM : Measurable f)
    (hB : ∀ x∈cloneUnitSquare,|f x|≤1) (hC : ContinuousWithinAt f cloneUnitSquare (u,v)) :
    Tendsto (fun k=>cloneWindowValue u v k D) atTop (𝓝 (cloneRetainedPin u v D)) ∧
      cloneRetainedPin u v D=f (u,v) := by
  have h' := (clone_original_window_tendsto hu hv D f hf hM hB hC).comp clone_pin_width_tendsto
  have hball := hB (u,v) ⟨hu,hv⟩
  have hT : Tendsto (fun k=>cloneWindowValue u v k D) atTop (𝓝 (f (u,v))) := by
    have h := clone_clip_cont.continuousAt.tendsto.comp h'
    simpa only [Function.comp_def,cloneWindowValue,clone_clip_eq hball] using h
  have he : cloneRetainedPin u v D=f (u,v) := by
    rw [cloneRetainedPin,(EReal.tendsto_coe.mpr hT).limsup_eq,EReal.toReal_coe,clone_clip_eq hball]
  exact ⟨he.symm ▸ hT,he⟩

theorem clone_thermal_unit {β t x : ℝ} (ht : t∈Icc (0:ℝ) β) (hx : 0≤x) :
    thermal β t x ∈ Icc (0:ℝ) 1 := by
  unfold thermal
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  have h₁ : Real.exp (-t*x)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr ht.1) hx)
  have h₂ : Real.exp (-(β-t)*x)≤1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr ht.2)) hx)
  have h := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  rw [sub_mul,one_mul,mul_sub,mul_one,← Real.exp_add,
    show -t*x+-(β-t)*x = -β*x by ring] at h
  linarith only [h]

theorem clone_folded_profile_bound {Γ β : ℝ} (hβ : 0<β) {z : GridSpace β} {μ : Measure ℝ}
    (hf : FoldedLaw β (profile Γ hβ z) μ) {x : ℝ×ℝ} (hx : x∈cloneUnitSquare) :
    |unitProfile Γ hβ z x|≤1 := by
  have hL (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : β*s∈Icc (0:ℝ) β :=
    ⟨mul_nonneg hβ.le hs.1,(mul_le_mul_of_nonneg_left hs.2 hβ.le).trans_eq (mul_one _)⟩
  have ha := hL _ hx.1
  have hb := hL _ hx.2
  have hτ : |β*x.1-β*x.2|∈Icc (0:ℝ) β := ⟨abs_nonneg _,abs_sub_le_iff.mpr
    ⟨by linarith only [ha.2,hb.1],by linarith only [ha.1,hb.2]⟩⟩
  change abs (profile Γ hβ z (abs (β*x.1-β*x.2)))≤1
  rw [hf.value _ hτ]
  have := hf.prob
  have hK : ∀ᵐ a ∂μ, thermal β |β*x.1-β*x.2| a∈Icc (0:ℝ) 1 :=
    hf.support.mono (fun _ ha=>clone_thermal_unit hτ ha)
  have hKi : Integrable (thermal β |β*x.1-β*x.2|) μ :=
    (integrable_const (1:ℝ)).mono' (thermal_kernel_cont ..).measurable.aestronglyMeasurable
      (hK.mono (fun _ q=>by rw [Real.norm_eq_abs,abs_of_nonneg q.1];exact q.2))
  rw [abs_of_nonneg (integral_nonneg_of_ae (hK.mono (fun _ q=>q.1)))]
  exact (integral_mono_ae hKi (integrable_const 1) (hK.mono (fun _ q=>q.2))).trans_eq (by simp)

theorem clone_folded_profile_symm {Γ β : ℝ} (hβ : 0<β) {z : GridSpace β} {μ : Measure ℝ}
    (hf : FoldedLaw β (profile Γ hβ z) μ) {t : ℝ} (ht : t∈Icc (0:ℝ) β) :
    profile Γ hβ z (β-t)=profile Γ hβ z t := by
  have h : β-t∈Icc (0:ℝ) β := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [hf.value _ h,hf.value _ ht]
  apply integral_congr_ae
  filter_upwards with x
  simp [thermal,add_comm]

theorem clone_retained_diagonal_pins {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k)) (j : ℕ)
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hΓ hβ 0 0 (i k)) atTop (𝓝 ρ))
    {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) :
    ∀ᵐ x ∂(ρ : Measure CloneRetained),
      Tendsto (fun k=>cloneWindowValue u v k (x.1 (j,j))) atTop
        (𝓝 (cloneRetainedPin u v (x.1 (j,j)))) := by
  obtain ⟨η,f,hmap,hm,he⟩ := r102_retained_original_kms hΓ hβ N hN i j hρ
  have hmap' := congrArg (fun q : ProbabilityMeasure CloneRetained=>(q:Measure CloneRetained)) hmap
  have hc : Measurable (fun x : CloneRetained=>x.1 (j,j)) :=
    ((continuous_apply (j,j)).comp (continuous_fst : Continuous (Prod.fst : CloneRetained→_))).measurable
  let P : CloneRetained→Prop := fun x=>Tendsto (fun k=>cloneWindowValue u v k (x.1 (j,j))) atTop
      (𝓝 (cloneRetainedPin u v (x.1 (j,j))))
  have hP : MeasurableSet {x | P x} :=
    measurableSet_tendsto_fun (fun k=>(clone_window_value_cont u v k).measurable.comp hc)
      ((clone_retained_pin_meas u v).comp hc)
  change ∀ᵐ x ∂(ρ : Measure CloneRetained),P x
  rw [← hmap']
  change ∀ᵐ x ∂((η : Measure (R102RetainedGrid β)).map Prod.fst),P x
  apply (ae_map_iff measurable_fst.aemeasurable hP).mpr
  filter_upwards [he] with x hx
  have hu := clone_representative_pin hu hv (x.1.1 (j,j)) (unitProfile Γ hβ x.2) hx.1
    (unit_cont hΓ hβ x.2).measurable
    (fun _ h=>clone_folded_profile_bound hβ hx.2.1 h)
    (unit_cont hΓ hβ x.2).continuousAt.continuousWithinAt
  exact hu.1

end SK
end
end
#print axioms SK.clone_representative_pin
#print axioms SK.clone_folded_profile_symm
#print axioms SK.clone_retained_diagonal_pins
