module
public import WeightedFrozenPoint15
public import WeightedEdgeStrip15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Measure
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ}

/-- A smooth, strictly detected spatial test whose entire closed support is
inside the requested neighborhood of an actual support point. -/
theorem support_test (ν:Measure (Vec n)) [IsFiniteMeasureOnCompacts ν] {x:Vec n}
    (hx:x∈ν.support) {O:Set (Vec n)} (nh:O∈𝓝 x):
    ∃f:Vec n→ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f⊆O ∧ (∀z,0≤f z) ∧ 0<∫z,f z ∂ν:=by
  obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp nh
  let D:=fun z:Vec n=>∑j,Complex.normSq (z j-x j)
  have ds:ContDiff ℝ ∞ D:=by
    apply ContDiff.sum;intro j _
    have e:ContDiff ℝ ∞ (fun y:Vec n=>y j-x j):=(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℂ) j).contDiff.sub contDiff_const
    exact ((Complex.reCLM.contDiff.comp e).mul (Complex.reCLM.contDiff.comp e)).add ((Complex.imCLM.contDiff.comp e).mul (Complex.imCLM.contDiff.comp e))
  let f:=fun z=>Real.smoothTransition (1-D z/(r/2)^2)
  have fs:ContDiff ℝ ∞ f:=Real.smoothTransition.contDiff.comp (contDiff_const.sub (ds.div_const _))
  have fn:∀z,0≤f z:=fun _=>Real.smoothTransition.nonneg _
  have fx:f x=1:=by simp [f,D,Real.smoothTransition.one_of_one_le]
  have st:Function.support f⊆closedBall x (r/2):=by
    intro z hz
    have pp:0<1-D z/(r/2)^2:=lt_of_not_ge (fun le=>hz (Real.smoothTransition.zero_of_nonpos le))
    have sm:D z<(r/2)^2:=(div_lt_one (by positivity)).mp (by linarith)
    rw [mem_closedBall,dist_eq_norm];apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have le:Complex.normSq (z j-x j)≤D z:=Finset.single_le_sum (fun k _=>Complex.normSq_nonneg (z k-x k)) (Finset.mem_univ j)
    rw [Complex.normSq_eq_norm_sq] at le
    change ‖z j-x j‖≤r/2;nlinarith [norm_nonneg (z j-x j)]
  have fk:=HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (r/2)) st
  refine ⟨f,fs,fk,(closure_minimal st isClosed_closedBall).trans ((Metric.closedBall_subset_ball (by linarith: r/2<r)).trans sub),fn,?_⟩
  rw [integral_pos_iff_support_of_nonneg fn (fs.continuous.integrable_of_hasCompactSupport fk)]
  apply (Measure.mem_support_iff_forall x).mp hx (Function.support f)
  exact fs.continuous.isOpen_support.mem_nhds (by simp [Function.mem_support,fx])

def unitBump (x:ℝ):ℝ:=Real.smoothTransition ((4-x^2)/3)
theorem unitBump_smooth:ContDiff ℝ ∞ unitBump:=Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
theorem unitBump_one {x:ℝ} (h:|x|≤1):unitBump x=1:=by
  apply Real.smoothTransition.one_of_one_le;rw [abs_le] at h;nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0≤1+x by linarith [h.1])]
theorem unitBump_zero {x:ℝ} (h:2≤|x|):unitBump x=0:=by
  apply Real.smoothTransition.zero_of_nonpos;nlinarith [sq_abs x,mul_self_le_mul_self (by norm_num:(0:ℝ)≤2) h]

def timeMask (s h:ℝ) (t:ℂ):ℝ:=unitBump t.re*unitBump ((t.im-s)/h)
theorem timeMask_smooth (s h:ℝ):ContDiff ℝ ∞ (timeMask s h):=
  (unitBump_smooth.comp Complex.reCLM.contDiff).mul (unitBump_smooth.comp ((Complex.imCLM.contDiff.sub contDiff_const).div_const h))
theorem timeMask_nonneg (s h:ℝ) (t:ℂ):0≤timeMask s h t:=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
theorem timeMask_one (s:ℝ) {h:ℝ} (hp:0<h) (t:ℂ) (r:|t.re|≤1) (i:|t.im-s|≤h):timeMask s h t=1:=by
  rw [timeMask,unitBump_one r,unitBump_one (by rwa [abs_div,abs_of_pos hp,div_le_one hp]),mul_one]
theorem timeMask_supp (s:ℝ) {h:ℝ} (hp:0<h):
    HasCompactSupport (timeMask s h) ∧ tsupport (timeMask s h)⊆{t| |t.im-s|≤2*h}:=by
  let T:Set ℂ:={t| |t.re|≤2}∩{t| |t.im-s|≤2*h}
  have tc:IsClosed T:=(isClosed_le Complex.continuous_re.abs continuous_const).inter (isClosed_le ((Complex.continuous_im.sub continuous_const).abs) continuous_const)
  have sub:Function.support (timeMask s h)⊆T:=by
    intro t ht;change |t.re|≤2 ∧ |t.im-s|≤2*h;constructor
    · exact le_of_not_ge (fun bad=>ht (by simp [timeMask,unitBump_zero bad]))
    · apply le_of_not_ge;intro bad
      have z:2≤|(t.im-s)/h|:=by rwa [abs_div,abs_of_pos hp,le_div_iff₀ hp]
      exact ht (by simp [timeMask,unitBump_zero z])
  have ts:=closure_minimal sub tc
  refine ⟨HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℂ) (2+2*h+|s|)) ?_,fun _ hz=>(ts hz).2⟩
  intro t ht;have re:|t.re|≤2:= (sub ht).1;have im:|t.im-s|≤2*h:=(sub ht).2
  have a:=abs_sub_le t.im s 0
  simp only [sub_zero] at a
  rw [mem_closedBall,dist_zero_right];exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
end EAC.ResultI.Weighted15.Fan
end
