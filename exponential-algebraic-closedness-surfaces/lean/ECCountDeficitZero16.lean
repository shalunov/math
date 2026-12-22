module
public import ECCountScalarDeficit16
public import WeightedChargePitch16
@[expose] public section
noncomputable section
open Filter Set Topology Metric Real
open scoped Classical NNReal
namespace EACJensen16
/-- On all sheets, including persistent ties, a fixed normalized logarithmic deficit forces
an actual isolated zero exponentially close, uniformly over every chart with the indicated old-scale costs. -/
theorem two_rate_zero {a b:ℕ}(ab:a<b)(J:ℕ)(ε:ℝ)(ep:0<ε):
    ∃δ>0,∀C:ℝ,∀ᶠX:ℝ in atTop,∀(f:ℂ→ℂ)(r:ℝ≥0),
      exp (-(C*X^a))≤(r:ℝ)→AnalyticOnNhd ℂ f (closedBall 0 r)→‖f 0‖≤exp (-(ε*X^b))→
      (∀z∈sphere (0:ℂ) r,‖f z‖≤exp (C*X^a))→
      (∃i:Fin (J+1),exp (-(C*X^a))≤‖iteratedDeriv i.val f 0/(i.val.factorial:ℂ)‖)→
      ∃z∈closedBall (0:ℂ) (exp (-(δ*X^b))), f z=0 ∧ analyticOrderAt f z≠⊤:=by
  obtain ⟨u,up,q,qp,bound⟩:=scalar_charge J
  let δ:=ε/q
  have dp:0<δ:=div_pos ep qp
  obtain ⟨D0,run⟩:=eventually_atTop.1 bound
  refine ⟨δ,dp,?_⟩
  intro C
  filter_upwards [Raw16.scale_absorb ab C 0 δ dp,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (D0/δ)] with X cost xp reach
  intro f r rr an sm cap hi
  let D:=δ*X^b
  have x1:1≤b:=by omega
  have xb:X≤X^b:=by simpa only [pow_one] using pow_le_pow_right₀ xp x1
  have hd:D0≤D:=by simpa only [D,mul_comm δ] using (div_le_iff₀ dp).mp (reach.trans xb)
  have dx:0≤D:=by dsimp [D];positivity
  have old:C*X^a≤D:=by simpa [D] using cost
  have logr:exp (-D)≤(r:ℝ):=(exp_le_exp.mpr (neg_le_neg old)).trans rr
  have eq:q*D=ε*X^b:=by dsimp [D,δ];field_simp
  obtain ⟨e,he,zeros⟩:=run D hd f r logr an (by simpa only [neg_mul,eq] using sm)
    (fun z hz=>(cap z hz).trans (exp_le_exp.mpr old))
    (hi.imp (fun _ h=>(exp_le_exp.mpr (neg_le_neg old)).trans h))
  have er:exp (-e*D)≤exp (-D):=by apply exp_le_exp.mpr;nlinarith [mul_nonneg (show 0≤e-1 by linarith [he.1]) dx]
  obtain ⟨z,hz,fz,isol⟩:=charge_root (an.mono (closedBall_subset_closedBall (er.trans logr))) zeros
  exact ⟨z,closedBall_subset_closedBall er hz,fz,isol⟩
end EACJensen16
end
