module

public import SKClonePureOscillatorFullReflection

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal Classical RealInnerProductSpace
namespace SK
set_option maxHeartbeats 800000

theorem r102_original_marked_expected_exact {n : ℕ} {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (g : Sample n) (F : History n→ℝ) :
    (∫ p,F p ∂clonePanelMarked Γ β 0 K g)=
      expoE (gibbsLoops (energy g) Γ β) (localMark β K) F := by
  let ν := gibbsLoops (energy g) Γ β
  have hp : IsProbabilityMeasure ν := gibbs_probability (energy g) hg hb.le
  have hM : clonePanelCorrection (n:=n) β 0 K=localMark β K := by
    ext p
    simp only [clonePanelCorrection,markTerm,zero_mul,add_zero,localMark]
  have hP : 0<expoZ (gibbsLoops (energy g) Γ β) (localMark β K) :=
    expo_pos (μ:=ν) (local_tilt_tame β K n)
  rw [clone_panel_marked_exact hg hb,hM,integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul
      ((local_tilt_tame β K n).1.exp.ennreal_ofReal) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hP.le),expoE,div_eq_mul_inv,mul_comm]

theorem r102_original_marked_expected_norm_tendsto {n : ℕ} {Γ β : ℝ}
    (hg : 0≤Γ) (hb : 0<β) (g : Sample n) {K : Kern} {Ks : ℕ→Kern}
    (hK : Tendsto Ks atTop (𝓝 K)) (F : History n→ℝ)
    (hF : AEStronglyMeasurable F (gibbsLoops (energy g) Γ β)) {B : ℝ} (hB : ∀ p,|F p|≤B) :
    Tendsto (fun m=>∫ p,F p ∂clonePanelMarked Γ β 0 (Ks m) g) atTop
      (𝓝 (∫ p,F p ∂clonePanelMarked Γ β 0 K g)) := by
  let ν := gibbsLoops (energy g) Γ β
  have hp : IsProbabilityMeasure ν := gibbs_probability (energy g) hg hb.le
  let C : ℝ := (n:ℝ)*(‖K‖+1)
  have hN : ∀ᶠ m in atTop, ‖Ks m‖≤‖K‖+1 := hK.norm.eventually
    (Iic_mem_nhds (lt_add_one _))
  have hLocal (p : History n) : Tendsto (fun m=>localMark β (Ks m) p) atTop (𝓝 (localMark β K p)) := by
    have c : Continuous (fun V : Kern=>localMark β V p) := by
      unfold localMark
      exact continuous_const.mul ((continuous_id : Continuous (id : Kern→Kern)).inner continuous_const)
    exact c.continuousAt.tendsto.comp hK
  have hNumer (f : History n→ℝ) (hf : AEStronglyMeasurable f ν) {A : ℝ} (H : ∀ p,|f p|≤A) :
      Tendsto (fun m=>∫ p,Real.exp (localMark β (Ks m) p)*f p ∂ν) atTop
        (𝓝 (∫ p,Real.exp (localMark β K p)*f p ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>Real.exp C*A)
    · exact Eventually.of_forall fun m=>((local_tilt_tame β (Ks m) n).1.exp.aestronglyMeasurable.mul hf)
    · filter_upwards [hN] with m hm
      apply ae_of_all _
      intro p
      have he : Real.exp (localMark β (Ks m) p)≤Real.exp C := by
        rw [Real.exp_le_exp]
        calc
          localMark β (Ks m) p ≤ |localMark β (Ks m) p| := le_abs_self _
          _ ≤ (n:ℝ)*‖Ks m‖ := by
            rw [localMark,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
            refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans ?_) (Nat.cast_nonneg _)
            exact (mul_le_mul_of_nonneg_left (cross_unit β p p) (norm_nonneg _)).trans_eq (mul_one _)
          _ ≤ C := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul he (H p) (abs_nonneg _) (Real.exp_pos _).le
    · exact integrable_const _
    · exact ae_of_all _ (fun p=>
        (Real.continuous_exp.continuousAt.tendsto.comp (hLocal p)).mul_const (f p))
  have hDen : Tendsto (fun m=>expoZ ν (localMark β (Ks m))) atTop (𝓝 (expoZ ν (localMark β K))) := by
    simpa only [mul_one,expoZ] using hNumer (fun _=>1) aestronglyMeasurable_const (A:=1) (fun _=>by simp)
  simp_rw [r102_original_marked_expected_exact hg hb]
  exact (hNumer F hF hB).div hDen (expo_pos (μ:=ν) (local_tilt_tame β K n)).ne'

theorem r102_original_marked_readout_tame {n : ℕ} (β : ℝ) (S : Finset ℝ) (F : HalfPins S n→ℝ) :
    Tame (fun p : History n=>F (forwardRead S p)*F (reflectRead S β p)) := by
  have mf : Measurable F := measurable_of_finite F
  have mread (d : ℝ→ℝ) : Measurable (fun p : History n=>(fun t : ↥S=>spinPath p (d t.val))) :=
    Measurable.of_eval (fun t=>(measurable_pi_apply (a:=d t.val)).comp spin_meas)
  let A := ∑ x : HalfPins S n,|F x|
  have hA (x : HalfPins S n) : |F x|≤A :=
    Finset.single_le_sum (fun y _=>abs_nonneg (F y)) (Finset.mem_univ x)
  exact ⟨(mf.comp (mread id)).mul (mf.comp (mread (fun t=>β-t))),A*A,fun p=>by
    rw [abs_mul]
    exact mul_le_mul (hA (forwardRead S p)) (hA (reflectRead S β p)) (abs_nonneg _)
      ((abs_nonneg (F (forwardRead S p))).trans (hA (forwardRead S p)))⟩

def R102MarkedSingleCylinderData (Γ β : ℝ) (K : Kern) : Prop :=
  ∀ (n : ℕ) (g : Sample n) (S : Finset ℝ), (∀ t∈S,t∈Icc 0 (β/2)) →
    (∀ x y,r102ReflectionMatrix S β (clonePanelMarked Γ β 0 K g) x y =
      r102ReflectionMatrix S β (clonePanelMarked Γ β 0 K g) y x) ∧
    (∀ F : HalfPins S n→ℝ,0≤∫ p,F (forwardRead S p)*F (reflectRead S β p) ∂
      clonePanelMarked Γ β 0 K g)

/-- Norm limit taken at each *fixed* volume, beta and disorder.
Independent replicas are formed from the resulting normalized full
mark, not before the limit or by selecting separate thermal states. -/
theorem r102_original_marked_cylinder_data_norm_limit {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {K : Kern} {Ks : ℕ→Kern} (hK : Tendsto Ks atTop (𝓝 K))
    (hKs : ∀ m,R102MarkedSingleCylinderData Γ β (Ks m)) :
    R102MarkedSingleCylinderData Γ β K := by
  intro n g S hs
  constructor
  · intro x y
    have hp := gibbs_probability (energy g) hg hb.le
    have hT (z w : HalfPins S n) := r102_original_marked_expected_norm_tendsto hg hb g hK
        (r102ReflectionAtom S β z w)
          (r102_reflection_atom_int _ S β z w).aestronglyMeasurable (B:=1)
          (fun p=>by unfold r102ReflectionAtom; split <;> simp)
    change (∫ p,r102ReflectionAtom S β x y p ∂clonePanelMarked Γ β 0 K g)=
      (∫ p,r102ReflectionAtom S β y x p ∂clonePanelMarked Γ β 0 K g)
    exact tendsto_nhds_unique (hT x y)
      ((hT y x).congr' (Eventually.of_forall fun m=>((hKs m n g S hs).1 x y).symm))
  · intro F
    obtain ⟨hm,B,hB⟩ := r102_original_marked_readout_tame β S F
    apply ge_of_tendsto'
      (r102_original_marked_expected_norm_tendsto hg hb g hK _ hm.aestronglyMeasurable hB)
    exact fun m=>(hKs m n g S hs).2 F

theorem r102_original_marked_reflection_from_data {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {K : Kern} (hK : R102MarkedSingleCylinderData Γ β K) : R102MarkedFiniteHalfReflection Γ β 0 K :=
  r102_marked_finite_from_single_copy hg hb
    (fun n g S hs=>(hK n g S hs).1)
    (fun n g S hs=>(hK n g S hs).2)

end SK
#print axioms SK.r102_original_marked_expected_norm_tendsto
#print axioms SK.r102_original_marked_cylinder_data_norm_limit
#print axioms SK.r102_original_marked_reflection_from_data
