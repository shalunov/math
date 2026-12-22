module
public import WeightedGateEnergy16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
namespace DepthCut
theorem positive_cost {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p):
    ∃k:ℝ,0≤k ∧∀{F:Plane→ℂ}{U:Set Plane},IsOpen U→AnalyticOnNhd ℂ F U→
    (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→tsupport χ⊆U→∀B:PatchBank F (regularCurve F U),
    ∀{T E:Set Plane},MeasurableSet T→MeasurableSet E→tsupport χ⊆T→∀u:Plane→ℝ,(∀p∈U,ContDiffAt ℝ 2 u p)→(∀q∈regularCurve F U,∀v,0≤curveLevi u q v)→∀val dl dr:ℝ,0≤dl→0≤dr→
    (∀p∈regularCurve F U∩T,p∉E→|u p-val|≤dl)→(∀p∈regularCurve F U∩T,|u p-val|≤dr)→
    (∫⁻x,ENNReal.ofReal (χ (B.point x)*curveLevi u (B.point x) (B.vel x)) ∂B.paramVolume)≤
      ENNReal.ofReal (dl*k)*B.area T+ENNReal.ofReal (dr*k)*B.area E:=by
  obtain ⟨k,kp,bb⟩:=spatial_levi_bound sc hc;refine ⟨k,kp,?_⟩
  intro F U op an active ss B T E tm em st u sm psh val dl dr dp rp near far
  have G:=green_near op an active B sc hc ss sm
  have C:=global_green op an active B sc hc ss (contDiff_const (c:=val))
  have z(v q:Plane):curveLevi (fun _:Plane=>val) q v=0:=by simp [curveLevi]
  have hzero:(∫x,B.readL (pairLevi (fun _=>val) χ) x ∂B.paramVolume)=0:=by rw [C.2.2];simp [PatchBank.readL,pairLevi,z]
  let P:=B.readL (pairLevi u χ)-B.readL (pairLevi (fun _=>val) χ)
  have ip:Integrable P B.paramVolume:=G.1.sub C.1
  have eq:(∫x,B.readL (pairLevi χ u) x ∂B.paramVolume)=∫x,P x ∂B.paramVolume:=by
    rw [←G.2.2,show (∫x,P x ∂B.paramVolume)=_ from integral_sub G.1 C.1,hzero,sub_zero]
  have pos:0≤ᵐ[B.paramVolume]B.readL (pairLevi χ u):=by
    filter_upwards [B.volume_mem] with x xm
    have inc:B.P x.1⊆regularCurve F U:=(subset_iUnion B.P x.1).trans B.total.subset
    exact mul_nonneg (nn _) (psh _ (inc xm.2) _)
  change (∫⁻x,ENNReal.ofReal (B.readL (pairLevi χ u) x) ∂B.paramVolume)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal G.2.1 pos,eq]
  calc ENNReal.ofReal (∫x,P x ∂B.paramVolume)≤ENNReal.ofReal (∫x,|P x| ∂B.paramVolume):=ENNReal.ofReal_le_ofReal (integral_mono ip ip.abs fun _=>le_abs_self _)
       _=∫⁻x,ENNReal.ofReal |(u (B.point x)-val)*curveLevi χ (B.point x) (B.vel x)| ∂B.paramVolume:=by
          rw [ofReal_integral_eq_lintegral_ofReal ip.abs (ae_of_all _ fun _=>abs_nonneg _)];apply lintegral_congr;intro x
          change ENNReal.ofReal |u (B.point x)*_ - val*_|=_;rw [sub_mul]
       _≤_:=B.excess_bound em tm st kp dp rp bb u (fun _=>val) near far
theorem gate_potential_cost {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p):
    ∃k:ℝ,0≤k ∧∀{F g:Plane→ℂ}{U:Set Plane},IsOpen U→AnalyticOnNhd ℂ F U→AnalyticOnNhd ℂ g U→
    (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→tsupport χ⊆U→∀B:PatchBank F (regularCurve F U),
    ∀{T E:Set Plane},MeasurableSet T→MeasurableSet E→tsupport χ⊆T→∀{c d m h:ℝ},0<c→0≤d→0≤m→0≤h→
    (∀q∈regularCurve F U∩T,‖g q‖≤Real.exp h)→(∀q∈regularCurve F U∩T,q∉E→Real.exp (-m)≤‖g q‖)→
    ∀sq:Bool,let u(q:Plane):=if sq then logRamp c d (g q)^2 else logRamp c d (g q)
    let gain:=2*(2*d+c*h)+1
    (∫⁻x,ENNReal.ofReal (χ (B.point x)*curveLevi u (B.point x) (B.vel x)) ∂B.paramVolume)≤
      ENNReal.ofReal (gain*(c*max m h)*k)*B.area T+ENNReal.ofReal (gain*(d+c*h)*k)*B.area E:=by
  obtain ⟨k,k0,cost⟩:=positive_cost sc hc nn;refine ⟨k,k0,?_⟩
  intro F g U op an ag active ss B T E tm em st c d m h cp dp mp hp upper lower sq u gain
  let r:=logRamp c d ∘g
  have sm(p)(h:p∈U):ContDiffAt ℝ 2 r p:=((smooth_logRamp cp d).of_le (by decide)).contDiffAt.comp p (((ag p h).contDiffAt (n:=2)).restrict_scalars ℝ)
  have ee:0≤c*max m h:=mul_nonneg cp.le (le_trans mp (le_max_left ..))
  have gg:1≤gain:=by dsimp [gain];nlinarith [mul_nonneg cp.le hp]
  have r0:ramp 0=0:=ramp_low le_rfl
  have nnr:0≤ramp d:=intervalIntegral.integral_nonneg dp (fun _ _=>Real.smoothTransition.nonneg _)
  have rd:ramp d≤d:=by simpa [r0,abs_of_nonneg nnr,abs_of_nonneg dp] using ramp_lip 0 d
  let val:=if sq then ramp d^2 else ramp d
  have bd(p)(pm:p∈regularCurve F U∩T)(z:ℝ)(zz:|r p-ramp d|≤z):|u p-val|≤gain*z:=by
    have en:=log_bounds cp mp hp dp (upper p pm)
    have p0:0≤r p:=nonneg_logRamp c d (g p);have z0:0≤z:=(abs_nonneg _).trans zz
    have add:|r p+ramp d|≤gain:=by
      rw [abs_of_nonneg (add_nonneg p0 nnr)];have pos:=le_abs_self (logRamp c d (g p)-ramp d)
      dsimp [r,gain];nlinarith [en.1,mul_nonneg cp.le hp]
    cases sq
    · change |r p-ramp d|≤_;exact zz.trans (le_mul_of_one_le_left z0 gg)
    · change |r p^2-ramp d^2|≤_
      rw [sq_sub_sq,abs_mul];exact (mul_le_mul add zz (abs_nonneg _) (zero_le_one.trans gg))
  refine cost op an active ss B tm em st u ?_ ?_ val _ _ (mul_nonneg (zero_le_one.trans gg) ee) (by dsimp [gain];positivity) ?_ ?_
  · intro p pu;cases sq
    · exact sm p pu
    · exact (sm p pu).pow 2
  · intro p pm v;cases sq
    · exact positive_spatial_ramp (ag p pm.1) cp d v
    · exact (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (energy_square_le (ag p pm.1) cp d v)
  · intro p pm no;exact bd p pm _ ((log_bounds cp mp hp dp (upper p pm)).2 (lower p pm no))
  · intro p pm;exact bd p pm _ (log_bounds cp mp hp dp (upper p pm)).1
end DepthCut
end EAC.ResultI.Weighted15.Divisor16
end
