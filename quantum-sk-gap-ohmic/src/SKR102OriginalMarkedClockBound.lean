module
public import SKClonePrimalMarkedGroupGeometry
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral ProbabilityTheory
open scoped ENNReal Classical RealInnerProductSpace
namespace SK

set_option maxHeartbeats 1800000

variable {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β} {K : Kern}
variable {N : ℕ→ℕ} {i : ∀ k,Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}

/-- The actual original marked supported diagonal retains the
pointwise |spin dyad|≤1 bound in every L² test. This proof uses that
same normalized fixed-K array, not a corrected, averaged substitute. -/
theorem r102_original_marked_support_test_bound
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    {x : CloneRetained} (hx : x∈(ρ:Measure CloneRetained).support)
    (j : ℕ) (J : Kern) :
    inner ℝ J (x.1 (j,j)) ≤ ∫ v,|J v| ∂clock2 := by
  have hc : Continuous (fun x : CloneRetained=>inner ℝ J (x.1 (j,j))) :=
    continuous_const.inner ((continuous_apply _).comp continuous_fst)
  refine clone_primal_marked_support_closed hρ (isClosed_le hc continuous_const) ?_ hx
  intro k p
  change inner ℝ J (Qblock β (p j))≤∫ v,|J v| ∂clock2
  rw [test_repr]
  have a : Integrable (J:ℝ×ℝ→ℝ) clock2 := (Lp.memLp J).integrable (by norm_num)
  have m : Measurable (J:ℝ×ℝ→ℝ) := (Lp.stronglyMeasurable J).measurable
  have b : Integrable (fun v=>J v*crossQ β (p j) (p j) v) clock2 := by
    refine a.norm.mono' (m.mul (cross_meas β (p j) (p j))).aestronglyMeasurable (ae_of_all _ fun v=>?_)
    rw [Real.norm_eq_abs (J v*crossQ β (p j) (p j) v),abs_mul,Real.norm_eq_abs (J v)]
    exact mul_le_of_le_one_right (abs_nonneg _) (cross_cap ..)
  refine integral_mono b a.abs fun v=>?_ 
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (cross_cap ..))

private theorem r102_marked_clamp_defect (x : ℝ) :
    (x-cloneClip x)*x-|x-cloneClip x|=(x-cloneClip x)^2 := by
  by_cases h : x < -1
  · have a : cloneClip x = -1 := by
      unfold cloneClip
      rw [min_eq_right (by linarith),max_eq_left h.le]
    rw [a,abs_of_nonpos (by linarith)]
    ring
  · by_cases h' : 1 < x
    · have a : cloneClip x = 1 := by
        unfold cloneClip
        rw [min_eq_left h'.le,max_eq_right (by norm_num)]
      rw [a,abs_of_nonneg (by linarith)]
      ring
    · have a := clone_clip_eq (abs_le.mpr ⟨le_of_not_gt h,le_of_not_gt h'⟩)
      rw [a,sub_self,abs_zero,zero_mul,zero_sub,neg_zero,zero_pow (by norm_num : (2:ℕ)≠0)]

/-- A continuous representative of a same-law marked supported spin
dyad is genuinely bounded on the closed clock square. The bound is not
a new stationary-phase assumption: use the exact positive L² defect
between the representative and its ±1 clipping. -/
theorem r102_original_marked_support_rep_bound
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    {x : CloneRetained} (hx : x∈(ρ:Measure CloneRetained).support) (j : ℕ)
    (f : ℝ×ℝ→ℝ) (hc : Continuous f) (M : ℝ) (hM : ∀ v,|f v|≤M)
    (rep : f=ᵐ[clock2] x.1 (j,j)) :
    ∀ v∈cloneUnitSquare, |f v|≤1 := by
  let T := fun v=>f v-cloneClip (f v)
  have ht (v : ℝ×ℝ) : ‖T v‖≤M+1 := by
    rw [Real.norm_eq_abs]
    exact (abs_sub ..).trans (add_le_add (hM v) (clone_clip_abs _))
  have hcT : Continuous T := hc.sub (clone_clip_cont.comp hc)
  have mT := MemLp.of_bound (p:=2) (μ:=clock2) hcT.aestronglyMeasurable (M+1) (ae_of_all _ ht)
  let J : Kern := mT.toLp T
  have b := r102_original_marked_support_test_bound hρ hx j J
  have e₀ : inner ℝ J (x.1 (j,j))=∫ v,T v*f v ∂clock2 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mT.coeFn_toLp,rep] with v vt vf
    rw [Real.inner_apply]
    change J v*(x.1 (j,j)) v=T v*f v
    change J v=T v at vt
    rw [vt,←vf]
  have e₁ : (∫ v,|J v| ∂clock2)=∫ v,|T v| ∂clock2 := by
    apply integral_congr_ae
    filter_upwards [mT.coeFn_toLp] with v hv
    change J v=T v at hv
    rw [hv]
  rw [e₀,e₁] at b
  have M0 : 0≤M := (abs_nonneg (f (0,0))).trans (hM _)
  have iM : Integrable (fun v=>T v*f v) clock2 :=
    (integrable_const ((M+1)*M)).mono' (hcT.mul hc).aestronglyMeasurable
      (ae_of_all _ fun v=>by
        rw [norm_mul,Real.norm_eq_abs (f v)]
        exact mul_le_mul (ht v) (hM v) (abs_nonneg _) (by linarith))
  have iT : Integrable (fun v=>|T v|) clock2 :=
    (integrable_const (M+1)).mono' hcT.abs.aestronglyMeasurable (ae_of_all _ fun v=>by
      rw [Real.norm_eq_abs,abs_abs,←Real.norm_eq_abs]
      exact ht v)
  have e₃ : (fun v=>T v*f v-|T v|)=(fun v=>T v^2) :=
    funext fun v=>r102_marked_clamp_defect (f v)
  have i₂ : Integrable (fun v=>T v^2) clock2 := e₃ ▸ iM.sub iT
  have h₂ : (∫ v,T v^2 ∂clock2)=0 := by
    apply le_antisymm _ (integral_nonneg (fun _=>sq_nonneg _))
    rw [← e₃,integral_sub iM iT]
    exact sub_nonpos.mpr b
  have he := (integral_eq_zero_iff_of_nonneg (fun v=>sq_nonneg (T v)) i₂).mp h₂
  have eq : f=ᵐ[clock2] fun v=>cloneClip (f v) := by
    filter_upwards [he] with v hv
    change T v^2=0 at hv
    apply sub_eq_zero.mp
    change T v=0
    by_contra h
    exact (sq_pos_of_ne_zero h).ne' hv
  intro v hv
  have sq := square_ext hc (clone_clip_cont.comp hc) eq hv
  calc
    |f v|=|cloneClip (f v)| := congrArg abs sq
    _≤1 := clone_clip_abs (f v)

end SK
end
end
#print axioms SK.r102_original_marked_support_rep_bound
