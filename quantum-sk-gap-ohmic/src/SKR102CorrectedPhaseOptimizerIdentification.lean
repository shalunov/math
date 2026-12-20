module

public import SKR102ActualMarkedPairModulus
public import SKCloneActualReplicaKernel
public import SKOneCircle
public import SKFenchelPoint

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
namespace SK
open SKPressureContact

def r102OriginalPhaseKernel {Γ β : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β) (a : ℝ)
    (X : Kern) : Kernel (Sample n) (History n) :=
  ⟨clonePanelMarked Γ β a X,clone_site_actual_marked_measure_meas hg hb a X⟩

instance r102_original_phase_markov {Γ β : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β) (a : ℝ)
    (X : Kern) : IsMarkovKernel (r102OriginalPhaseKernel (n:=n) hg hb a X) :=
  ⟨fun g=>clone_panel_marked_probability hg hb a X g⟩

def r102PhaseMeanTest {n : ℕ} (Γ β a : ℝ) (X J : Kern) (g : Sample n) :=
  ∫ p,inner ℝ J (Qblock β p) ∂clonePanelMarked Γ β a X g

def r102AnnealedPhaseMeanTest (n : ℕ) (Γ β a : ℝ) (X J : Kern) :=
  ∫ g : Sample n,r102PhaseMeanTest Γ β a X J g ∂disorder n

private theorem r102_mean_test_meas {Γ β a : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β) (X J : Kern) :
    Measurable (r102PhaseMeanTest (n:=n) Γ β a X J) := by
  exact ((test_meas n β J).stronglyMeasurable.integral_kernel
    (κ:=r102OriginalPhaseKernel hg hb a X)).measurable

private theorem r102_mean_test_integrable {Γ β a : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β) (X J : Kern) :
    Integrable (r102PhaseMeanTest (n:=n) Γ β a X J) (disorder n) := by
  apply Integrable.of_bound (r102_mean_test_meas hg hb X J).aestronglyMeasurable ‖J‖
  filter_upwards with g
  have := clone_panel_marked_probability hg hb a X g
  change ‖∫ p,inner ℝ J (Qblock β p) ∂clonePanelMarked Γ β a X g‖≤‖J‖
  have e := norm_integral_le_of_norm_le_const (μ:=clonePanelMarked Γ β a X g)
    (f:=fun p=>inner ℝ J (Qblock β p))
    (ae_of_all _ (fun p=>by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..))))
  simpa only [probReal_univ,mul_one] using e

/-- Exact sample pressure secant from the original same Γ, β and
same correction. No stationary, auxiliary or selected trial law is
substituted for the normalized marked terminal. -/
theorem r102_actual_finite_phase_support_sample {Γ β a t : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β)
    (hn : 0<n) (X J : Kern) (g : Sample n) :
    t*r102PhaseMeanTest Γ β a X J g≤
      samplePressure Γ β 1 a g (X+t • J)-samplePressure Γ β 1 a g X := by
  let μ := gibbsLoops (energy g) Γ β
  let V := clonePanelCorrection (n:=n) β a X
  let P := fun p : History n=>inner ℝ J (Qblock β p)
  have hp : IsProbabilityMeasure μ := gibbs_probability (energy g) hg hb.le
  have hv : Tame V := clone_panel_correction_tame β a X
  have ht := local_tilt_tame β (t • J) n
  have hloc (p : History n) : localMark β (t • J) p = ((n:ℝ)*t)*P p := by
    unfold localMark P
    rw [real_inner_smul_left]
    ring
  have hX : (fun p=>V p+localMark β (t • J) p)=clonePanelCorrection β a (X+t • J) := by
    funext p
    simp only [V,clonePanelCorrection,markTerm,localMark,inner_add_left]
    ring
  have m0 : (∫ p,P p ∂clonePanelMarked Γ β a X g)=expoE μ V P := by
    rw [clone_panel_marked_exact hg hb]
    change (∫ p,P p ∂ENNReal.ofReal (expoZ μ V)⁻¹ •
      μ.withDensity (fun p=>ENNReal.ofReal (Real.exp (V p))))=_
    rw [integral_smul_measure,integral_withDensity_eq_integral_toReal_smul hv.1.exp.ennreal_ofReal
      (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)),ENNReal.toReal_ofReal
      (inv_nonneg.mpr (expo_pos hv).le),smul_eq_mul,expoE,div_eq_inv_mul]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  have step := expo_shift_lower (μ:=μ) hv ht
  rw [hX,show localMark (n:=n) β (t • J)=fun p=>((n:ℝ)*t)*P p from funext hloc,
    expo_cmul,←m0] at step
  have logs (W : Kern) :
      Real.log (volumeZ Γ β 1 a W g)=
        Real.log (markedZ Γ β 0 g)+Real.log (expoZ μ (clonePanelCorrection β a W)) := by
    rw [clone_panel_volume_exact hg hb]
    change Real.log (markedZ Γ β 0 g*expoZ μ (clonePanelCorrection β a W))=_
    have pos : 0<markedZ Γ β 0 g := volume_pos hg hb 1 0 0 g
    exact Real.log_mul pos.ne' (expo_pos (μ:=μ) (clone_panel_correction_tame β a W)).ne' 
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  unfold samplePressure
  rw [←sub_div,le_div_iff₀ hn',logs,logs,add_sub_add_left_eq_sub]
  change (t*(∫ p,P p ∂clonePanelMarked Γ β a X g))*(n:ℝ)≤_
  exact (show _=((n:ℝ)*t)*(∫ p,P p ∂clonePanelMarked Γ β a X g) by ring).trans_le step

theorem r102_actual_finite_annealed_phase_support {Γ β a t : ℝ} {n : ℕ}
    (hg : 0≤Γ) (hb : 0<β) (hn : 0<n) (X J : Kern) :
    t*r102AnnealedPhaseMeanTest n Γ β a X J≤
      quenched n Γ β 1 a (X+t • J)-quenched n Γ β 1 a X := by
  unfold r102AnnealedPhaseMeanTest quenched
  rw [←integral_const_mul,←integral_sub (pressure_int hg hb n 1 a (X+t • J))
    (pressure_int hg hb n 1 a X)]
  exact integral_mono ((r102_mean_test_integrable hg hb X J).const_mul t)
    ((pressure_int hg hb n 1 a (X+t • J)).sub (pressure_int hg hb n 1 a X))
    (fun g=>r102_actual_finite_phase_support_sample hg hb hn X J g)

/-- At a genuine optimizer, the corrected pressure contact identifies
any Hilbert-test cluster value of the actual corrected marked mean
with that *same* optimizer. This uses both signed tangent tests,
not an assumed convex-hull or uniqueness property. -/
theorem r102_corrected_marked_cluster_matches_optimizer
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y Z : Kern}
    (opt : Y∈optimizerSet β (physicalF Γ β) K)
    {φ : ℕ→ℕ} (hφ : Tendsto φ atTop atTop)
    (h : ∀ J : Kern,Tendsto (fun k=>r102AnnealedPhaseMeanTest (φ k) Γ β (-(β^2/4))
      (shiftedMark (β^2/4) K Y) J) atTop (𝓝 (inner ℝ J Z))) :
    Z=Y := by
  let X := shiftedMark (β^2/4) K Y
  have sup (J : Kern) (t : ℝ) :
      t*inner ℝ J Z≤physicalF Γ β (X+t • J)-physicalF Γ β X := by
    have L := (h J).const_mul t
    have F := physicalF_exact hg hb
    have R := ((F (X+t • J)).sub (F X)).comp hφ
    apply le_of_tendsto_of_tendsto L R
    filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with k hk
    simpa only [correctedPressure,one_pow,one_mul,Function.comp_apply,X] using
      (r102_actual_finite_annealed_phase_support (t:=t) (a:=-(β^2/4)) hg hb hk X J)
  apply ext_inner_right ℝ
  intro J
  have f := contact_derivative hg hb (physicalF_exact hg hb) opt
  have g : HasDerivAt (fun t : ℝ=>X+t • J) J 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const J).const_add X
  have f' : HasFDerivAt (physicalF Γ β) (InnerProductSpace.toDual ℝ Kern Y) (X+(0:ℝ) • J) := by
    simpa only [zero_smul,add_zero,X] using f
  have fJ := f'.comp_hasDerivAt (0:ℝ) g
  have d : HasDerivAt (fun t : ℝ=>physicalF Γ β (X+t • J)) (inner ℝ Y J) 0 := by
    rw [InnerProductSpace.toDual_apply_apply] at fJ
    exact fJ
  have q := d.sub ((hasDerivAt_id' (0:ℝ)).mul_const (inner ℝ J Z))
  have mn : IsLocalMin (fun t : ℝ=>physicalF Γ β (X+t • J)-t*inner ℝ J Z) 0 := by
    refine (Eventually.of_forall (fun t=>?_))
    simp only [zero_smul,add_zero,zero_mul,sub_zero]
    linarith only [sup J t]
  have v := mn.hasDerivAt_eq_zero q
  rw [one_mul,sub_eq_zero] at v
  rw [real_inner_comm Z J] at v
  exact v.symm

#print axioms SK.r102_actual_finite_phase_support_sample
#print axioms SK.r102_actual_finite_annealed_phase_support
#print axioms SK.r102_corrected_marked_cluster_matches_optimizer
end SK

