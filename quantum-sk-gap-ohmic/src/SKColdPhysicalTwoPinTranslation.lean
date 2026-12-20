module
public import SKColdCenteredTwoPinMesh

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

/-- Two independently specified marks on the same actual normalized
centered physical loop, with the same periodized Gibbs action. -/
def physicalCyclicPairResponse (μ : Measure PathP) (β : ℝ) (K : ℝ→ℝ) (s t : ℝ) : ℝ :=
  freeResponse (physicalLoopPrior μ β) (β/2) (periodizedBath β K)
    (fun y=>signP y s*signP y t)

theorem centered_distinct_mesh_moving_pair_limit
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β s t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ z,0≤K z) (hm : AntitoneOn K (Ici (0:ℝ)))
    {u v : ℕ→ℝ} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun m=>ratioP (physicalLoopPrior μ β) (centeredDistinctWeight hβ K m)
      (fun y=>signP y (u m)*signP y (v m))) atTop
      (𝓝 (physicalCyclicPairResponse μ β K s t)) := by
  let ν := physicalLoopPrior μ β
  let _ : IsProbabilityMeasure ν := physicalLoopPrior_probability prior hΓ hβ
  let W := centeredDistinctWeight hβ K
  let R (m : ℕ) (x y : ℝ) := ratioP ν (W m) (fun p=>signP p x*signP p y)
  have hF : Tendsto (fun m=>R m s t) atTop (𝓝 (physicalCyclicPairResponse μ β K s t)) :=
    centered_distinct_mesh_bounded_test_limit (ν:=ν) hβ hC hI he hp hm
      (F:=fun _ y=>signP y s*signP y t)
      (fun m=>(signCoordP s).mul (signCoordP t))
      (fun m y=>by rw [abs_mul,signUnitP,signUnitP,one_mul])
      (fun _=>tendsto_const_nhds)
  obtain ⟨B,hB,hBK⟩ := periodizedBath_uniform_bounded hβ hI he hp hm
  let D := β^2*B/2
  let c := ((μ (physicalLoopEvent β))⁻¹).toReal
  let C := (Real.exp D*c)/Real.exp (-D)
  have hW (m : ℕ) : Measurable (W m) := centeredDistinctWeight_meas hβ K m
  have hw (m : ℕ) (y : PathP) : Real.exp (-D)≤W m y ∧ |W m y|≤Real.exp D :=
    centeredDistinctWeight_uniform hβ hBK m y
  have hZ (m : ℕ) : Real.exp (-D)≤∫ y,W m y ∂ν := by
    have hI' : Integrable (W m) ν :=
      (integrable_const (Real.exp D)).mono' (hW m).aestronglyMeasurable
        (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs]; exact (hw m y).2)
    simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul,mul_one] using
      integral_mono (integrable_const (Real.exp (-D))) hI' (fun y=>(hw m y).1)
  have hSwap (m : ℕ) (x y : ℝ) : R m x y=R m y x := by
    have e : (fun p : PathP=>signP p x*signP p y)=(fun p=>signP p y*signP p x) :=
      funext fun p=>mul_comm _ _
    exact congrArg (ratioP ν (W m)) e
  have hOne (m : ℕ) (a b c' : ℝ) : |R m a b-R m a c'|≤C*(1-rho Γ |c'-b|) := by
    have hZ' := (Real.exp_pos (-D)).trans_le (hZ m)
    have h := physicalLoop_weighted_pin_modulus prior hΓ hβ (hW m)
      (fun y=>(hw m y).2) hZ' a b c'
    change |R m a b-R m a c'|≤_ at h ⊢
    refine h.trans ?_
    have hK : 0≤1-rho Γ |c'-b| := by
      apply sub_nonneg.mpr
      unfold rho
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
    have hnumer : 0≤Real.exp D*(c*(1-rho Γ |c'-b|)) :=
      mul_nonneg (Real.exp_pos D).le (mul_nonneg ENNReal.toReal_nonneg hK)
    change Real.exp D*(c*(1-rho Γ |c'-b|))/(∫ y,W m y ∂ν)≤_
    refine (div_le_div_of_nonneg_left hnumer (Real.exp_pos (-D)) (hZ m)).trans_eq ?_
    unfold C
    ring
  let e (a b : ℝ) := C*(1-rho Γ |a-b|)
  have hApprox (m : ℕ) : |R m (u m) (v m)-R m s t|≤e t (v m)+e s (u m) := by
    have h₁ := hOne m (u m) (v m) t
    have h₂ := hOne m t (u m) s
    rw [hSwap m t (u m),hSwap m t s] at h₂
    exact (abs_sub_le _ (R m (u m) t) _).trans (add_le_add h₁ h₂)
  have heLim {a : ℝ} {f : ℕ→ℝ} (hf : Tendsto f atTop (𝓝 a)) :
      Tendsto (fun m=>e a (f m)) atTop (𝓝 0) := by
    have hc : Continuous (e a) := by unfold e rho; fun_prop
    simpa only [e,Function.comp_def,sub_self,abs_zero,rho,mul_zero,Real.exp_zero] using
      ((hc.tendsto a).comp hf)
  have hE := (heLim hv).add (heLim hu)
  rw [add_zero] at hE
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hE.eventually (gt_mem_nhds (half_pos hε)),
    (Metric.tendsto_nhds.mp hF) (ε/2) (half_pos hε)] with m ha hb
  rw [Real.dist_eq] at hb ⊢
  exact (abs_sub_le _ (R m s t) _).trans_lt (by linarith only [(hApprox m).trans_lt ha,hb])

/-- True normalized arbitrary-pair stationarity on the original
physical circle for an explicitly supplied principal displacement.
All three real representatives are strictly inside the chosen
centered period. The proof is the exact same finite ring slide,
followed by physical two-sided pin continuity. In particular it
does not extend the raw response outside the period. -/
theorem physicalCyclicResponse_interior_two_pin_translate_mod
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β t₁ t₂ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ z,0≤K z) (hm : AntitoneOn K (Ici (0:ℝ)))
    (k : ℤ) (h₁ : |t₁|<β/2) (h₂ : |t₂|<β/2)
    (hΔ : |t₂-t₁-β*(k:ℝ)|<β/2) :
    physicalCyclicPairResponse μ β K t₁ t₂ =
      physicalCyclicResponse μ β K (t₂-t₁-β*(k:ℝ)) := by
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let z₁ (m : ℕ) := rightSampleDisp g m t₁
  let z₂ (m : ℕ) := rightSampleDisp g m t₂
  let v₁ (m : ℕ) := g.step m*(z₁ m:ℝ)
  let v₂ (m : ℕ) := g.step m*(z₂ m:ℝ)
  let w (m : ℕ) := v₂ m-v₁ m-β*(k:ℝ)
  let z (m : ℕ) := z₂ m-z₁ m-(r m:ℤ)*k
  let ν := physicalLoopPrior μ β
  let R (m : ℕ) (s t : ℝ) := ratioP ν (centeredDistinctWeight hβ K m)
    (fun y=>signP y s*signP y t)
  have hv₁ : Tendsto v₁ atTop (𝓝 t₁) :=
    (timeLimit g t₁).congr (fun m=>(rightSampleDisp_time g m t₁).symm)
  have hv₂ : Tendsto v₂ atTop (𝓝 t₂) :=
    (timeLimit g t₂).congr (fun m=>(rightSampleDisp_time g m t₂).symm)
  have hw : Tendsto w atTop (𝓝 (t₂-t₁-β*(k:ℝ))) := (hv₂.sub hv₁).sub_const _
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  have hqR (m : ℕ) : g.step m*(q m:ℝ)=β/2 := by
    rw [hsc m]
    simp only [r,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hz (m : ℕ) : g.step m*(z m:ℝ)=w m := by
    change g.step m*((z₂ m-z₁ m-(r m:ℤ)*k:ℤ):ℝ)=_
    rw [Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    dsimp only [w,v₁,v₂]
    rw [hsc m]
    ring
  have hEq : ∀ᶠ m in atTop,R m (v₁ m) (v₂ m)=R m 0 (w m) := by
    filter_upwards [hv₁.eventually (Ioo_mem_nhds (abs_lt.mp h₁).1 (abs_lt.mp h₁).2),
      hv₂.eventually (Ioo_mem_nhds (abs_lt.mp h₂).1 (abs_lt.mp h₂).2),
      hw.eventually (Ioo_mem_nhds (abs_lt.mp hΔ).1 (abs_lt.mp hΔ).2)] with m H₁ H₂ Hw
    let _ : NeZero (r m) := ⟨by dsimp [r,q]; omega⟩
    let E : (ZMod (r m)→Parity)→ℝ := spinExpect (summablePeriodAction (r:=r m) physicalDisp (physicalDispJ Γ (g.step m) K))
    have hTags (j : ℤ) (hj : g.step m*(j:ℝ)∈Ioo (-(β/2)) (β/2)) :
        -(q m:ℤ)≤j ∧ j<(q m:ℤ) := by
      have hL : g.step m*(-(q m:ℝ))≤g.step m*(j:ℝ) := by
        rw [mul_neg,hqR]
        exact hj.1.le
      have hR : g.step m*(j:ℝ)<g.step m*(q m:ℝ) := by rw [hqR]; exact hj.2
      exact ⟨by exact_mod_cast (mul_le_mul_iff_right₀ (g.pos m)).mp hL,
        by exact_mod_cast (mul_lt_mul_iff_right₀ (g.pos m)).mp hR⟩
    have hTab (a b : ℤ) (ha' : g.step m*(a:ℝ)∈Ioo (-(β/2)) (β/2))
        (hb' : g.step m*(b:ℝ)∈Ioo (-(β/2)) (β/2)) :
        E (endpointParity (project (r m) a) (project (r m) b))=
          R m (g.step m*(a:ℝ)) (g.step m*(b:ℝ)) :=
      actual_centered_cyclic_sample_two prior hΓ hβ (g.pos m) hI he hp hm (r m) (q m)
        rfl (hsc m) a b (hTags a ha').1 (hTags a ha').2 (hTags b hb').1 (hTags b hb').2
    have Hz : g.step m*(z m:ℝ)∈Ioo (-(β/2)) (β/2) := (hz m).symm ▸ Hw
    have H0 : g.step m*((0:ℤ):ℝ)∈Ioo (-(β/2)) (β/2) := by
      simp only [Int.cast_zero,mul_zero]
      exact ⟨by linarith,by linarith⟩
    have hMod : project (r m) (z m)=project (r m) (z₂ m)-project (r m) (z₁ m) := by
      simp only [z,project,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
        zero_mul,sub_zero]
    have hSlide :
        E (endpointParity (project (r m) (z₁ m)) (project (r m) (z₂ m)))=
          E (endpointParity (0:ZMod (r m)) (project (r m) (z m))) := by
      rw [hMod,sub_eq_add_neg]
      have h := summable_period_pair_translate physicalDisp (physicalDispJ Γ (g.step m) K)
        (project (r m) (z₁ m)) (project (r m) (z₂ m)) (-(project (r m) (z₁ m)))
      simpa only [E,add_neg_cancel] using h
    calc
      _ = E (endpointParity (project (r m) (z₁ m)) (project (r m) (z₂ m))) :=
        (hTab _ _ H₁ H₂).symm
      _ = _ := hSlide
      _ = _ := by simpa only [project,Int.cast_zero,mul_zero,hz m] using hTab 0 (z m) H0 Hz
  exact tendsto_nhds_unique
    ((centered_distinct_mesh_moving_pair_limit prior hΓ hβ hC hI he hp hm
      hv₁ hv₂).congr' hEq)
    (centered_distinct_mesh_moving_pair_limit prior hΓ hβ hC hI he hp hm
      tendsto_const_nhds hw)

theorem physicalCyclicResponse_interior_two_pin_translate
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β t₁ t₂ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ z,0≤K z) (hm : AntitoneOn K (Ici (0:ℝ)))
    (h₁ : |t₁|<β/2) (h₂ : |t₂|<β/2) (hΔ : |t₂-t₁|<β/2) :
    physicalCyclicPairResponse μ β K t₁ t₂=physicalCyclicResponse μ β K (t₂-t₁) := by
  simpa only [Int.cast_zero,mul_zero,sub_zero] using
    physicalCyclicResponse_interior_two_pin_translate_mod prior hΓ hβ hC hI he hp hm
      (0:ℤ) h₁ h₂ (by simpa only [Int.cast_zero,mul_zero,sub_zero] using hΔ)

end SKCold
end
#print axioms SKCold.centered_distinct_mesh_moving_pair_limit
#print axioms SKCold.physicalCyclicResponse_interior_two_pin_translate_mod
#print axioms SKCold.physicalCyclicResponse_interior_two_pin_translate
