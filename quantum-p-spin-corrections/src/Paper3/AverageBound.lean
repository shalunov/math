module

public import Paper3.SignAverage
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {m : Measure Loop} [IsFiniteMeasure m] {r : ℝ}
variable {E : Set (Paths n)}

theorem inner_sign (hs : Symmetric m) (hp : 2 ≤ p) (hn : 0 < n) (hβ : 0 ≤ β)
    (he : MeasurableSet E) (hc : Small p β E) (v : Paths n) (hv : v ∈ E) :
    (∫ w in E, jointWeight p β (w,v) ∂law m n) ≤ price β n * weight p β v *
      integralZ m p β (hull E) := by
  let F := E.indicator (fun w => jointWeight p β (w,v))
  have hj := joint_B n p hβ
  have hf : B (fun w => jointWeight p β (w,v)) := by
    obtain ⟨b,_,hb⟩ := hj.bd
    exact B.of_bound (hj.meas.comp (measurable_id.prodMk measurable_const)) fun w => hb (w,v)
  have hi : Integrable F (law m n) := (hf.int _).indicator he
  have ht (s : Spin n) (_ : s ∈ univ) : Integrable (fun w => F (turns s w)) (law m n) :=
    (turns_law hs s).integrable_comp_of_integrable hi
  have hu (s : Spin n) : (∫ w, F (turns s w) ∂law m n) = ∫ w, F w ∂law m n := by
    rw [← integral_map (turns_meas s).aemeasurable
      (hf.meas.indicator he).aestronglyMeasurable,(turns_law hs s).map_eq]
  have hl := integral_mono (integrable_finsetSum univ ht)
    ((((weight_B n p hβ).int (law m n)).indicator (hull_meas he)).const_mul
      (price β n * weight p β v) |>.const_mul ((2:ℝ)^n))
    (sign_average hp hn hc v hv)
  rw [integral_finsetSum _ ht,integral_const_mul,integral_const_mul,
    integral_indicator (hull_meas he)] at hl
  simp only [hu,sum_const,card_univ,card_spin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hl
  rw [← integral_indicator he]
  exact le_of_mul_le_mul_left hl (by positivity)

theorem pair_bound (hs : Symmetric m) (hp : 2 ≤ p) (hn : 0 < n) (hβ : 0 ≤ β)
    (he : MeasurableSet E) (hc : Small p β E) :
    (∫ g, pathTrace ((law m n).restrict E) β g ^ 2 ∂disorder n p) ≤
      price β n * integralZ m p β (hull E) * integralZ m p β E := by
  let ν := (law m n).restrict E
  have hi := (joint_B n p hβ).int (ν.prod ν)
  rw [(pair_second ν p hβ).2,integral_prod_symm _ hi]
  unfold integralZ
  rw [← integral_const_mul]
  refine integral_mono_ae hi.integral_prod_right
    (((weight_B n p hβ).int ν).const_mul _) ?_
  filter_upwards [ae_restrict_mem (μ:=law m n) he] with v hv
  exact (inner_sign hs hp hn hβ he hc v hv).trans_eq (by unfold integralZ;ring)
end Paper3.Lap
