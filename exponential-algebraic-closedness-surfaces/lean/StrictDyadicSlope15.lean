module
public import StrictFirstDerivative15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15

theorem dyadic_increment (f:ℝ→ℝ) (j:ℕ) {c:ℝ} (p:0<c)
    (asym:Tendsto (fun x=>f x / x^(j+1)) atTop (𝓝 c)) :
    ∃M:ℝ,0<M ∧∀ᶠ x in atTop,M*x^(j+1) ≤ f (2*x)-f x := by
  have d:Tendsto (fun x:ℝ=>2*x) atTop atTop:=(tendsto_const_mul_atTop_of_pos (by norm_num : 0<(2:ℝ))).mpr tendsto_id
  have ratio:Tendsto (fun x=> (f (2*x)-f x)/x^(j+1)) atTop (𝓝 (c*(2:ℝ)^(j+1)-c)):=by
    apply (((asym.comp d).mul_const ((2:ℝ)^(j+1))).sub asym).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change f (2*x)/(2*x)^(j+1)*2^(j+1)-f x/x^(j+1)=(f (2*x)-f x)/x^(j+1)
    rw [mul_pow];field_simp
  have pw:1<(2:ℝ)^(j+1):=one_lt_pow₀ (by norm_num) (by omega)
  let M:ℝ:=(c*2^(j+1)-c)/2
  have large:0<c*2^(j+1)-c:=by nlinarith [mul_lt_mul_of_pos_left pw p]
  refine ⟨M,half_pos large,?_⟩
  filter_upwards [ratio.eventually (eventually_gt_nhds (by dsimp [M];linarith : M<c*2^(j+1)-c)),eventually_gt_atTop (0:ℝ)] with x bd hx
  exact (le_div_iff₀ (pow_pos hx _)).mp bd.le

/-- Dyadic increments and monotonicity give a true, uniform lower derivative bound of the
right order. No claim about differentiating the asymptotic expansion is used. -/
theorem positive_slope (f:ℝ→ℝ) (j:ℕ) {c U:ℝ} (p:0<c)
    (asym:Tendsto (fun x=>f x / x^(j+1)) atTop (𝓝 c)) (df:∀x∈Ioi U,DifferentiableAt ℝ f x)
    (mono:MonotoneOn (deriv f) (Ioi U) ∨AntitoneOn (deriv f) (Ioi U)) :
    ∃k:ℝ,0<k ∧∀ᶠ x in atTop,k*x^j ≤ deriv f x := by
  obtain ⟨M,mp,growth⟩:=dyadic_increment f j p asym
  have pick:∀ᶠ x:ℝ in atTop,∃z∈Ioo x (2*x),M*x^j≤deriv f z:=by
    filter_upwards [growth,eventually_gt_atTop U,eventually_gt_atTop (0:ℝ)] with x inc ux xp
    have le:x<2*x:=by linarith
    obtain ⟨z,hz,h⟩:=exists_deriv_eq_slope f le (fun y hy=>(df y (lt_of_lt_of_le ux hy.1)).continuousAt.continuousWithinAt)
      (fun y hy=>(df y (ux.trans hy.1)).differentiableWithinAt)
    refine ⟨z,hz,?_⟩
    rw [h,show 2*x-x=x by ring]
    apply (le_div_iff₀ xp).mpr
    simpa only [pow_succ,mul_assoc] using inc
  rcases mono with h|h
  · have ht:Tendsto (fun x:ℝ=>x/2) atTop atTop:=(tendsto_div_const_atTop_of_pos (by norm_num : 0<(2:ℝ))).mpr tendsto_id
    refine ⟨M/2^j,by positivity,?_⟩
    filter_upwards [ht.eventually pick,ht.eventually (eventually_gt_atTop U),eventually_gt_atTop U] with x ⟨z,hz,low⟩ ux xu
    have bound:=h (show z∈Ioi U from ux.trans hz.1) xu (show z≤x from by linarith [hz.2])
    convert low.trans bound using 1
    rw [div_pow];ring
  · refine ⟨M,mp,?_⟩
    filter_upwards [pick,eventually_gt_atTop U] with x ⟨z,hz,low⟩ xu
    exact low.trans (h xu (xu.trans hz.1) hz.1.le)

theorem signed_slope (f:ℝ→ℝ) (j:ℕ) {c U:ℝ} (p:c≠0)
    (asym:Tendsto (fun x=>f x/x^(j+1)) atTop (𝓝 c)) (df:∀x∈Ioi U,DifferentiableAt ℝ f x)
    (mono:MonotoneOn (deriv f) (Ioi U) ∨AntitoneOn (deriv f) (Ioi U)) :
    ∃k:ℝ,0<k ∧∀ᶠ x in atTop,k*x^j ≤ |deriv f x| := by
  rcases lt_or_gt_of_ne p with hp|hp
  · have as':Tendsto (fun x=>(-f x)/x^(j+1)) atTop (𝓝 (-c)):=by simpa only [neg_div] using asym.neg
    have mo:MonotoneOn (deriv (-f)) (Ioi U) ∨AntitoneOn (deriv (-f)) (Ioi U):=by
      rw [deriv.neg']
      exact mono.elim (fun h=>Or.inr h.neg) (fun h=>Or.inl h.neg)
    obtain ⟨k,kp,h⟩:=positive_slope (-f) j (neg_pos.mpr hp) as' (fun x hx=>(df x hx).neg) mo
    refine ⟨k,kp,h.mono fun x hu=>?_⟩
    rw [deriv.neg'] at hu
    exact hu.trans (neg_le_abs _)
  · obtain ⟨k,kp,h⟩:=positive_slope f j hp asym df mono
    exact ⟨k,kp,h.mono (fun x hx=>hx.trans (le_abs_self _))⟩
end EAC.ResultI.Phase15
end
