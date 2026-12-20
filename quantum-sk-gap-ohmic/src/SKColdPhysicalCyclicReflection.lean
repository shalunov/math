module
public import SKColdPhysicalPinModulus
public import SKColdActualFixedPeriodUnconditional

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

/-- Exact finite original ring reflection is translation followed by
interchanging the two identical spin pins; no new law is assigned. -/
theorem summable_period_pair_neg {r : ℕ} [NeZero r] (d : ℕ→ℕ) (J : ℕ→ℝ) (z : ZMod r) :
    spinExpect (summablePeriodAction d J) (endpointParity 0 z)=
      spinExpect (summablePeriodAction d J) (endpointParity 0 (-z)) := by
  have h := summable_period_pair_translate d J 0 z (-z)
  rw [zero_add,add_neg_cancel] at h
  simpa only [endpointParity,add_comm] using h

private theorem distinct_weight_meas {r : ℕ} (h : ℝ) (P : ℝ→ℝ) (x : Fin (r+1)→ℝ) :
    Measurable (fun y=>Real.exp (distinctCyclicAction h P x y)) := by
  apply Real.measurable_exp.comp
  unfold distinctCyclicAction
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.mul ((signCoordP _).mul (signCoordP _))

private theorem distinctAction_abs_uniform {r : ℕ} {h β B : ℝ} (hsc : β=h*(r:ℝ))
    {P : ℝ→ℝ} (hK : ∀ x,|P x|≤B) (x : Fin (r+1)→ℝ) (y : PathP) :
    |distinctCyclicAction h P x y|≤β^2*B/2 := by
  let U (i j : Fin r) := P (x j.castSucc-x i.castSucc)*
    (signP y (x i.castSucc)*signP y (x j.castSucc))
  have hU (i j : Fin r) : |U i j|≤B := by
    simpa only [U,abs_mul,signUnitP,one_mul,mul_one] using hK (x j.castSucc-x i.castSucc)
  have hi (i : Fin r) : |∑ j : Fin r,U i j|≤(r:ℝ)*B := by
    apply (Finset.abs_sum_le_sum_abs (U i) Finset.univ).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using (Finset.sum_le_sum fun j (_ : j∈(Finset.univ : Finset (Fin r)))=>hU i j)
  have hD : |∑ i : Fin r,∑ j : Fin r,U i j|≤(r:ℝ)*((r:ℝ)*B) := by
    apply (Finset.abs_sum_le_sum_abs (fun i=>∑ j : Fin r,U i j) Finset.univ).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using (Finset.sum_le_sum fun i (_ : i∈(Finset.univ : Finset (Fin r)))=>hi i)
  change |(h^2/2)*∑ i : Fin r,∑ j : Fin r,U i j|≤_
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤h^2/2),hsc]
  exact (mul_le_mul_of_nonneg_left hD (by positivity)).trans_eq (by ring)

/-- The literal original centered rate-Γ loop, not just a periodic
extension, has equal positive and negative interior lag. Both marks
use the same finite original normalized ring and the same limiting
path law. Two-sided mark convergence is justified by the physical
telegraph displacement bound, not by assuming left-continuous paths. -/
theorem physicalCyclicResponse_interior_even
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ s,0≤K s) (hm : AntitoneOn K (Ici (0:ℝ)))
    (ht : |t| < β/2) : physicalCyclicResponse μ β K t=physicalCyclicResponse μ β K (-t) := by
  let P := periodizedBath β K
  let ν := physicalLoopPrior μ β
  let _ : IsProbabilityMeasure ν := physicalLoopPrior_probability prior hΓ hβ
  obtain ⟨B,hB,hBK⟩ := periodizedBath_uniform_bounded hβ hI he hp hm
  have hPC : Continuous P := periodizedBath_continuous hβ hC hI he hp hm
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let x (m : ℕ) := centeredCycleGrid (q m) (g.step m)
  let W (m : ℕ) (y : PathP) := Real.exp (distinctCyclicAction (g.step m) P (x m) y)
  let D := β^2*B/2
  let c := ((μ (physicalLoopEvent β))⁻¹).toReal
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  have hqR (m : ℕ) : g.step m*(q m:ℝ)=β/2 := by
    rw [hsc m]
    simp only [r,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hW (m : ℕ) : Measurable (W m) := distinct_weight_meas _ _ _
  have hw (m : ℕ) (y : PathP) : Real.exp (-D)≤W m y ∧ |W m y|≤Real.exp D := by
    have h := abs_le.mp (distinctAction_abs_uniform (hsc m) hBK (x m) y)
    exact ⟨Real.exp_le_exp.mpr h.1,by
      dsimp [W]; rw [abs_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr h.2⟩
  have hZ (m : ℕ) : Real.exp (-D) ≤ ∫ y,W m y ∂ν := by
    have hI' : Integrable (W m) ν :=
      (integrable_const _).mono' (hW m).aestronglyMeasurable (Eventually.of_forall fun y=>by
        rw [Real.norm_eq_abs]; exact (hw m y).2)
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul,mul_one] using
      (integral_mono (integrable_const (Real.exp (-D))) hI' (fun y=>(hw m y).1))
  have hG : ∀ᶠ m in atTop,∀ y,
      freeMeshAction g m (β/2) P y=inclusiveCyclicAction (g.step m) P (x m) y := by
    filter_upwards [g.left.eventually (eventually_ge_atTop (β/2)),
      g.right.eventually (eventually_ge_atTop (β/2))] with m hL hR y
    rw [←hqR m] at hL hR ⊢
    have h₁ : q m≤(g.root m).val := by
      exact_mod_cast (mul_le_mul_iff_right₀ (g.pos m)).mp hL
    have h₂ : (g.root m).val+q m≤g.edges m := by
      have hh := (mul_le_mul_iff_right₀ (g.pos m)).mp hR
      have h' : ((g.root m).val:ℝ)+q m≤g.edges m := by linarith
      exact_mod_cast h'
    exact inclusive_cyclic_action_eq g m (q m) h₁ h₂ _ y
  let R (m : ℕ) (v : ℝ) := ratioP ν (W m) (fun y=>signP y 0*signP y v)
  have hLim {v : ℕ→ℝ} {a : ℝ} (hv : Tendsto v atTop (𝓝 a)) :
      Tendsto (fun m=>R m (v m)) atTop (𝓝 (physicalCyclicResponse μ β K a)) := by
    have hF : Tendsto (fun m=>R m a) atTop (𝓝 (physicalCyclicResponse μ β K a)) :=
      distinct_cyclic_mesh_ratio_limit (ν:=ν) g r hsc x (u:=fun _=>a)
        tendsto_const_nhds (Eventually.of_forall fun _=>le_rfl) hPC hB hBK hG
    let C := (Real.exp D*c)/Real.exp (-D)
    have hDiff (m : ℕ) : |R m (v m)-R m a|≤C*(1-rho Γ |a-v m|) := by
      have hZ' := (Real.exp_pos (-D)).trans_le (hZ m)
      have hh := physicalLoop_weighted_pin_modulus prior hΓ hβ (hW m) (fun y=>(hw m y).2)
        hZ' 0 (v m) a
      dsimp [R]
      refine hh.trans ?_
      have hk : 0≤1-rho Γ |a-v m| := by
        apply sub_nonneg.mpr
        unfold rho
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
      have hnumer : 0≤Real.exp D*(c*(1-rho Γ |a-v m|)) := by
        exact mul_nonneg (Real.exp_pos D).le (mul_nonneg ENNReal.toReal_nonneg hk)
      change Real.exp D*(c*(1-rho Γ |a-v m|))/(∫ y,W m y ∂ν)≤_
      refine (div_le_div_of_nonneg_left hnumer (Real.exp_pos (-D)) (hZ m)).trans_eq ?_
      unfold C
      ring
    have hCont : Continuous (fun u : ℝ=>C*(1-rho Γ |a-u|)) := by unfold rho; fun_prop
    have hεLim : Tendsto (fun m=>C*(1-rho Γ |a-v m|)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,sub_self,abs_zero,rho,mul_zero,Real.exp_zero] using
        ((hCont.tendsto a).comp hv)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hεLim.eventually (gt_mem_nhds (half_pos hε)),
      (Metric.tendsto_nhds.mp hF) (ε/2) (half_pos hε)] with m ha hb
    rw [Real.dist_eq] at hb ⊢
    exact (abs_sub_le _ (R m a) _).trans_lt (by linarith only [(hDiff m).trans_lt ha,hb])
  let z (m : ℕ) := rightSampleDisp g m t
  let u (m : ℕ) := g.step m*(z m:ℝ)
  have hu : Tendsto u atTop (𝓝 t) :=
    (timeLimit g t).congr (fun m=>(rightSampleDisp_time g m t).symm)
  have hEq : ∀ᶠ m in atTop,R m (u m)=R m (-(u m)) := by
    filter_upwards [hu.eventually (Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)] with m ht'
    let _ : NeZero (r m) := ⟨by dsimp [r,q]; omega⟩
    have hTab (j : ℤ) (hj : g.step m*(j:ℝ)∈Ioo (-(β/2)) (β/2)) :
        spinExpect (summablePeriodAction physicalDisp (physicalDispJ Γ (g.step m) K))
          (endpointParity (0:ZMod (r m)) (project (r m) j))=R m (g.step m*(j:ℝ)) := by
      have hL : -(q m:ℤ)≤j := by
        have hh : g.step m*(-(q m:ℝ))≤g.step m*(j:ℝ) := by
          rw [mul_neg,hqR]; exact hj.1.le
        exact_mod_cast (mul_le_mul_iff_right₀ (g.pos m)).mp hh
      have hR : j<(q m:ℤ) := by
        have hh : g.step m*(j:ℝ)<g.step m*(q m:ℝ) := by rw [hqR]; exact hj.2
        exact_mod_cast (mul_lt_mul_iff_right₀ (g.pos m)).mp hh
      exact actual_centered_cyclic_sample prior hΓ hβ (g.pos m) hI he hp hm
        (r m) (q m) rfl (hsc m) j hL hR
    have hNeg : g.step m*((-(z m):ℤ):ℝ)∈Ioo (-(β/2)) (β/2) := by
      rw [Int.cast_neg,mul_neg]
      exact ⟨by linarith only [ht'.2],by linarith only [ht'.1]⟩
    rw [←hTab (z m) ht',←show g.step m*((-(z m):ℤ):ℝ)=-(u m) by simp [u],←hTab (-(z m)) hNeg]
    simpa only [project,Int.cast_neg] using
      summable_period_pair_neg physicalDisp (physicalDispJ Γ (g.step m) K) (project (r m) (z m))
  exact tendsto_nhds_unique ((hLim hu).congr' hEq) (hLim hu.neg)

end SKCold
end
#print axioms SKCold.summable_period_pair_neg
#print axioms SKCold.physicalCyclicResponse_interior_even
