module
public import WeightedJetCharging16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open Complex
open scoped NNReal ENNReal
theorem series_tail {J:ℕ}(p:ℕ→ℂ)(x z:ℂ)(rad M:ℝ)(hr:0<rad)(mp:0≤M)(small:‖x‖≤rad/2)
    (eq:HasSum (fun n=>p n*x^n) z)(bound:∀n,‖p n‖≤M*rad⁻¹^n):
    ‖z-jetPoly (fun i:Fin (J+1)=>p i.val) x‖ ≤ 2*M*rad⁻¹^(J+1)*‖x‖^(J+1):=by
  let q:=rad⁻¹*‖x‖
  have qp:0≤q:=by dsimp [q];positivity
  have sm:q≤1/2:=by dsimp [q];rw [inv_mul_eq_div];exact (div_le_iff₀ hr).mpr (by linarith)
  have est(n:ℕ):‖p n*x^n‖≤M*q^n:=by
    rw [norm_mul,norm_pow];dsimp [q];rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound n) (pow_nonneg (norm_nonneg _) _)
  let C:=M*q^(J+1)
  have Cp:0≤C:=mul_nonneg mp (pow_nonneg qp _)
  have v(n:ℕ):‖p (n+(J+1))*x^(n+(J+1))‖≤C*(1/2:ℝ)^n:=by
    apply (est _).trans;rw [pow_add];dsimp [C]
    calc
      _=M*q^(J+1)*q^n:=by ring
      _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ qp sm _) Cp
  have ge:= (hasSum_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num : (1/2:ℝ)<1)).mul_left C
  have su:Summable (fun n=>‖p (n+(J+1))*x^(n+(J+1))‖):=ge.summable.of_nonneg_of_le (fun _=>norm_nonneg _) v
  have h:=eq.summable.sum_add_tsum_nat_add (J+1)
  rw [eq.tsum_eq] at h
  have sub:z-jetPoly (fun i:Fin (J+1)=>p i.val) x=∑' n,p (n+(J+1))*x^(n+(J+1)):=by
    unfold jetPoly;rw [Fin.sum_univ_eq_sum_range (fun k=>p k*x^k) (J+1)]
    linear_combination -h
  rw [sub];apply (norm_tsum_le_tsum_norm su).trans
  apply (su.tsum_le_tsum v ge.summable).trans;rw [ge.tsum_eq];dsimp [C,q];rw [mul_pow];ring_nf <;> exact le_rfl

theorem cauchy_tail {J:ℕ}(rad:ℝ≥0)(hr:0<rad)(M:ℝ)(mp:0≤M)
    (an:AnalyticOnNhd ℂ f (closedBall c rad))(bounded:∀z∈sphere c rad,‖f z‖≤M)
    (z:ℂ)(sm:‖z-c‖≤(rad:ℝ)/2):
    let P:=cauchyPowerSeries f c rad
    ‖f z-jetPoly (fun i:Fin (J+1)=>P.coeff i.val) (z-c)‖ ≤2*M*(rad:ℝ)⁻¹^(J+1)*‖z-c‖^(J+1):=by
  intro P
  have pr:0<(rad:ℝ):=hr
  have aj:HasFPowerSeriesOnBall f P c rad:=an.differentiableOn.hasFPowerSeriesOnBall hr
  have ins:z-c∈Metric.eball (0:ℂ) (rad:ℝ≥0∞):=by
    rw [Metric.mem_eball,edist_lt_coe];change dist (z-c) 0<(rad:ℝ);rw [dist_zero_right];linarith
  have sum:=aj.hasSum ins
  have eq:HasSum (fun n=>P.coeff n*(z-c)^n) (f z):=by
    simpa [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm,add_sub_cancel] using sum
  have cm:circleAverage (fun z=>‖f z‖) c rad≤M:=by
    apply circleAverage_mono_on_of_le_circle
    · exact ((an.continuousOn.mono sphere_subset_closedBall).norm.circleIntegrable rad.coe_nonneg)
    · simpa [abs_of_pos pr] using bounded
  apply series_tail _ _ _ _ _ pr mp sm eq
  intro n;rw [←FormalMultilinearSeries.norm_apply_eq_norm_coef]
  apply (norm_cauchyPowerSeries_le f c (rad:ℝ) n).trans
  rw [abs_of_pos pr];apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact cm
end EACJensen16
end
