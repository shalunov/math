module
public import SlowRenewal
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.CauchyIntegral


/-! Disk -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
open Metric
variable {r s : ℝ} {g : ℂ → ℂ} {z : ℂ}
abbrev Segment6 := Set.Icc (0:ℝ) 1
def edge6 (t : ℝ) : Segment6 :=
  ⟨(1+Real.cos t)/2,by constructor <;> linarith [Real.cos_le_one t,Real.neg_one_le_cos t]⟩
def pk6 (s : ℝ) (x : Segment6) := 1/((1-x.val)*s^2+x.val)
def cay6 (z : ℂ) := (1+z)/(1-z)
def rad6 (g : ℂ → ℂ) (r : ℝ) (z : ℂ) := g (cay6 (r*z))
def inv6 (s : ℝ) := ((s-1)/(s+1):ℝ)

theorem pk6pos (h : 0 < s) (x : Segment6) : 0 < (1-x.val)*s^2+x.val := by
  have a := x.property.1
  have b := x.property.2
  rcases eq_or_lt_of_le a with l|l
  · rw [← l];simp [sq_pos_of_pos h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr b) (sq_nonneg _)) l

theorem pk6cont (h : 0 < s) : Continuous (pk6 s) :=
  continuous_const.div (by fun_prop) (fun x => (pk6pos h x).ne')

theorem cay6pos (h : ‖z‖ < 1) : 0 < (cay6 z).re := by
  have a : 1-z ≠ 0 := sub_ne_zero.mpr (by intro e;rw [←e] at h; simp at h)
  rw [cay6,Complex.div_re,← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr a)
  have p : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg z]
  rw [Complex.normSq_apply] at p
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.add_im,Complex.sub_im,Complex.one_im]
  nlinarith

theorem inv6ball (h : 0 < s) : (inv6 s : ℂ) ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,inv6,abs_div,abs_of_pos (show 0<s+1 by positivity)]
  rw [div_lt_iff₀ (by positivity),abs_lt];constructor <;> linarith

theorem inv6cay (h : 0 < s) : cay6 (inv6 s) = s := by
  have a : (s:ℂ)+1 ≠ 0 := by exact_mod_cast (by linarith : s+1 ≠ 0)
  unfold inv6 cay6;push_cast
  have b : (1:ℂ)-(s-1:ℂ)/(s+1) ≠ 0 := sub_ne_zero.mpr (by
    intro e;have j := (eq_div_iff a).mp e;have v : (2:ℂ)=0 := by linear_combination j
    exact two_ne_zero v)
  field_simp
  ring

theorem rad6dc (h : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (hr : 0 ≤ r) (er : r < 1) : DiffContOnCl ℂ (rad6 g r) (ball 0 1) := by
  have j (x : ℂ) (a : ‖x‖ ≤ 1) : DifferentiableAt ℂ (rad6 g r) x := by
    have w : ‖(r:ℂ)*x‖ < 1 := by rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr];nlinarith
    have b : 1-(r:ℂ)*x ≠ 0 := sub_ne_zero.mpr (by intro e;rw [←e] at w; simp at w)
    exact (h _ (cay6pos w)).comp x (show DifferentiableAt ℂ (fun z : ℂ => cay6 (r*z)) x by
      unfold cay6;fun_prop (disch := assumption))
  refine ⟨fun x a => (j x (mem_ball_zero_iff.mp a).le).differentiableWithinAt, fun x a =>
    (j x ?_).continuousAt.continuousWithinAt⟩
  exact mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall a)

end Marked
end
end

/-! Disk2 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
open Metric
variable {r s : ℝ} {g : ℂ → ℂ} {z : ℂ}

theorem edge6c : Continuous edge6 := by unfold edge6;fun_prop
theorem edge6pk (h : 0 < s) (t : ℝ) :
    (‖circleMap 0 1 t - 0‖^2-‖(inv6 s:ℂ)-0‖^2) /
    ‖(circleMap 0 1 t-0)-((inv6 s:ℂ)-0)‖^2 = s * pk6 s (edge6 t) := by
  simp only [sub_zero,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_ofReal,
    Complex.conj_ofReal,Complex.mul_re,circleMap_zero_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero]
  rw [Complex.normSq_eq_norm_sq,norm_circleMap_zero,abs_one]
  have v := pk6pos h (edge6 t)
  have q : 1^2+inv6 s*inv6 s-2*(1*Real.cos t-0)*inv6 s =
      4 * ((1-(edge6 t).val)*s^2+(edge6 t).val)/(s+1)^2 := by
    unfold edge6 inv6;dsimp;field_simp;ring
  rw [show 1^2+inv6 s*inv6 s-2*(1*Real.cos t*inv6 s) =
    4 * ((1-(edge6 t).val)*s^2+(edge6 t).val)/(s+1)^2 by rw [← q]; ring]
  unfold pk6 inv6;field_simp;ring

def tor6 := volume.restrict (Set.Ioc (0:ℝ) (2*Real.pi))
def wt6 (f : ℂ → ℂ) (t : ℝ) := (f (circleMap 0 1 t)).re / (2*Real.pi)
def bd6 (f : ℂ → ℂ) := (tor6.withDensity (fun t => ENNReal.ofReal (wt6 f t))).map edge6

theorem circ6c {f : ℂ → ℂ} (d : DiffContOnCl ℂ f (ball 0 1)) :
    Continuous (fun t => f (circleMap 0 1 t)) := by
  apply d.continuousOn.comp_continuous (continuous_circleMap _ _)
  intro t
  rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,norm_circleMap_zero,abs_one]

theorem disk6rep {f : ℂ → ℂ} (d : DiffContOnCl ℂ f (ball 0 1))
    (p : ∀ t, 0 ≤ (f (circleMap 0 1 t)).re) (h : 0 < s) :
    (∫ x, pk6 s x ∂bd6 f) = (f (inv6 s)).re/s := by
  have u := d.circleAverage_poissonKernel_smul' (inv6ball h)
  rw [Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity)] at u
  simp_rw [edge6pk h] at u
  have c := circ6c d
  have v : Continuous (wt6 f) := (Complex.continuous_re.comp c).div_const _
  rw [bd6,integral_map edge6c.measurable.aemeasurable (pk6cont h).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul v.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have a (t) : 0 ≤ wt6 f t := div_nonneg (p t) (by positivity)
  simp_rw [ENNReal.toReal_ofReal (a _), smul_eq_mul]
  have i := ((continuous_const (y:=s)).mul ((pk6cont h).comp edge6c) |>.smul c :
    Continuous (fun t => (s * pk6 s (edge6 t)) • f (circleMap 0 1 t))).integrableOn_Icc
      (μ:=volume) (a:=0) (b:=2*Real.pi)
  rw [←u,Complex.smul_re,smul_eq_mul]
  have r := integral_re (f:=fun t => (s * pk6 s (edge6 t)) • f (circleMap 0 1 t)) (i.mono_set Ioc_subset_Icc_self)
  simp only [RCLike.re_to_complex,Complex.smul_re,smul_eq_mul] at r
  rw [← r,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  unfold wt6;field_simp

end Marked
end
end

/-! Disk3 -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
open Metric
variable {r s : ℝ} {g : ℂ → ℂ} {z : ℂ}

theorem bd6fin {f : ℂ → ℂ} (d : DiffContOnCl ℂ f (ball 0 1)) : IsFiniteMeasure (bd6 f) := by
  have v : Continuous (wt6 f) := (Complex.continuous_re.comp (circ6c d)).div_const _
  have i : Integrable (wt6 f) tor6 :=
    (v.integrableOn_Icc (μ:=volume) (a:=0) (b:=2*Real.pi)).mono_set Ioc_subset_Icc_self
  have := isFiniteMeasure_withDensity_ofReal i.hasFiniteIntegral
  unfold bd6
  infer_instance

theorem disk6lim (h : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (a : ∀ z : ℂ, 0 < z.re → 0 ≤ (g z).re) :
    ∃ ρ : Measure Segment6, IsFiniteMeasure ρ ∧
      ∀ s : ℝ, 0 < s → (∫ x, pk6 s x ∂ρ) = (g s).re/s := by
  let R (n : ℕ) : ℝ := 1-1/(n+1:ℝ)
  have l (n) : 0 ≤ R n := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simp))
  have u (n) : R n < 1 := sub_lt_self _ (by positivity)
  have d (n) := rad6dc h (l n) (u n)
  have p (n t) : 0 ≤ (rad6 g (R n) (circleMap 0 1 t)).re := by
    apply a _ (cay6pos _)
    rw [norm_mul,norm_circleMap_zero,abs_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (l n)]
    exact u n
  let m (n : ℕ) : FiniteMeasure Segment6 := ⟨_,bd6fin (d n)⟩
  have b (n) : (m n).mass ≤ (g 1).re.toNNReal := by
    have e := disk6rep (d n) (p n) one_pos
    simp [pk6,inv6,rad6,cay6] at e
    have q : ((m n).mass : ℝ) = (g 1).re := by
      rw [← ENNReal.coe_toReal,FiniteMeasure.ennreal_mass]
      exact e
    exact_mod_cast (q.trans_le (Real.le_coe_toNNReal _))
  obtain ⟨ρ,_,v⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Segment6
    (g 1).re.toNNReal).exists_mapClusterPt (f:=atTop) (u:=m) (le_principal_iff.mpr
      (show ∀ᶠ n in atTop, m n ∈ {a : FiniteMeasure Segment6 | a.mass ≤ (g 1).re.toNNReal} from
        Eventually.of_forall b))
  let l' := (𝓝 ρ) ⊓ Filter.map m atTop
  have : l'.NeBot := ClusterPt.neBot v
  have k : Tendsto id l' (𝓝 ρ) := tendsto_id.mono_left inf_le_left
  refine ⟨ρ,by infer_instance,fun s hs => ?_⟩
  have w := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp k
    (BoundedContinuousFunction.mkOfCompact ⟨_,pk6cont hs⟩)
  have j : Tendsto (fun n => R n) atTop (𝓝 1) := by
    have e := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    simpa [R] using ((tendsto_const_nhds (x:=(1:ℝ))).sub e)
  have y : ContinuousAt (fun r : ℝ => (rad6 g r (inv6 s)).re / s) 1 := by
    have z : (1:ℂ)-inv6 s ≠ 0 := sub_ne_zero.mpr (by
      intro e;have o := mem_ball_zero_iff.mp (inv6ball hs);rw [←e] at o;simp at o)
    have y : 0 < (cay6 ((↑(1:ℝ):ℂ)*inv6 s)).re := by simpa [inv6cay hs]
    unfold rad6
    apply ContinuousAt.div_const
    apply Complex.continuous_re.continuousAt.comp (f:=fun r : ℝ => g (cay6 (r*inv6 s)))
    exact (h _ y).continuousAt.comp (f:=fun r : ℝ => cay6 (r*inv6 s))
      (show ContinuousAt (fun r : ℝ => cay6 (r*inv6 s)) 1 by
        unfold cay6;fun_prop (disch:=simpa using z))
  apply tendsto_nhds_unique w
  have o := y.tendsto.comp j
  simp only [rad6,Complex.ofReal_one,one_mul,inv6cay hs,Function.comp_def] at o
  apply Tendsto.mono_left _ (show l' ≤ Filter.map m atTop from inf_le_right)
  rw [tendsto_map'_iff]
  exact o.congr' (Eventually.of_forall fun n => (disk6rep (d n) (p _) hs).symm)

end Marked
end
end


#check Marked.pk6pos
#print axioms Marked.pk6pos
#check Marked.pk6cont
#print axioms Marked.pk6cont
#check Marked.cay6pos
#print axioms Marked.cay6pos
#check Marked.inv6ball
#print axioms Marked.inv6ball
#check Marked.inv6cay
#print axioms Marked.inv6cay
#check Marked.rad6dc
#print axioms Marked.rad6dc
#check Marked.edge6c
#print axioms Marked.edge6c
#check Marked.edge6pk
#print axioms Marked.edge6pk
#check Marked.circ6c
#print axioms Marked.circ6c
#check Marked.disk6rep
#print axioms Marked.disk6rep
#check Marked.bd6fin
#print axioms Marked.bd6fin
#check Marked.disk6lim
#print axioms Marked.disk6lim
