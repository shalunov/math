module
public import SKClonePrimalMarkedRetarget
public import SKCloneOriginalEndpointMiddleSmoke
public import SKCloneGroupedThermoOrder

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK
set_option maxHeartbeats 2300000
variable {Γ β T s q : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]
    {d : ℕ} {W : Type} [Fintype W]

/-- Original positive external mark throughout the true group
bound, volume limit first. The heat predictor and actual pressure
are evaluated at the same marked X, and the Gaussian covariance
compensator stays based on the physical D. -/
theorem clone_primal_marked_retained_pressure_limit
    (hΓ : 0≤Γ) (hβ : 0<β) (hd : 0<d)
    (hs : s∈Set.Icc (0:ℝ) 1) (hT : T∈Set.Icc (0:ℝ) 1) (hsT : s≤T)
    (hqT : q≤T) (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (K₀ ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0))
    (hOpt : ρ∈optimizerSet β (physicalF Γ β) K₀)
    (hContact : continuumPrice Γ β (shiftedMark (β^2/4) K₀ ρ) α=physicalF Γ β (shiftedMark (β^2/4) K₀ ρ))
    (word : W→Fin d) (θ E : ℝ) (hE : 0≤E) {bB : ℝ}
    (hPred : Tendsto (fun k=>
        let a := clockIndex k s
        let b := clockIndex k T
        let w := slabMass α k
        let w' := fun j=>w (a+j)
        let r := width β k
        let X := clonePrimalMarkedTouch β K₀ ρ
        let F := printedScalarTerminal Γ β X (level k b)
        pull r w a (heatTower w' (fun _=>r) (b-a) F)
          (fun y=>∏ i,pull r w' (b-a) F
            (cloneOriginalSingleSpinRead hΓ hβ X (level k b) (cloneOriginalPerCopyWord β word i)) y) 0)
        atTop (𝓝 bB))
    (δ : ℝ) (hδ : 0<δ) :
    let D := cloneGroupTerminal d (probeMark hβ 0) ρ s
    ∀ᶠ n in atTop,cloneFreeGroup n (Fin d) Γ β (cloneExactGroupWindow β D E)≠0→
      (∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K₀ D E word g ∂disorder n)≤
        (d:ℝ)*envelope β (physicalF Γ β) K₀+θ*bB+θ^2/2+β^2*(d:ℝ)^2*E^2/4+δ := by
  intro D
  let a := fun k=>clockIndex k s
  let b := fun k=>clockIndex k T
  let w := fun k=>slabMass α k
  let w' := fun k j=>w k (a k+j)
  let r := width β
  let X := clonePrimalMarkedTouch β K₀ ρ
  let F := fun k=>printedScalarTerminal Γ β X (level k (b k))
  let P := fun k=>pull (r k) (w k) (a k) (heatTower (w' k) (fun _=>r k) (b k-a k) (F k))
    (fun y=>∏ i,pull (r k) (w' k) (b k-a k) (F k)
      (cloneOriginalSingleSpinRead hΓ hβ X (level k (b k)) (cloneOriginalPerCopyWord β word i)) y) 0
  change Tendsto P atTop (𝓝 bB) at hPred
  let Tgt := (d:ℝ)*envelope β (physicalF Γ β) K₀
  let Z := fun k=>clonePrimalMarkedScalarReference Γ β d K₀ ρ α k+(d:ℝ)*(2*heatModulus (r k))
  have hZ := (clone_primal_marked_scalar_reference_contact hΓ hβ d K₀ ρ
    hα0 hContact hOpt).add ((modulus_vanish β).const_mul (d:ℝ))
  rw [mul_zero,add_zero] at hZ
  change Tendsto Z atTop (𝓝 Tgt) at hZ
  let ν := fun k : ℕ=>1/((k:ℝ)+1)
  have hν : Tendsto ν atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx (k : ℕ) := clone_original_prevolume_center_approx (T:=T) hβ ρ (ε:=ν k) (by unfold ν; positivity)
  choose p u hU using hx
  let ρ' := fun k=>cloneFiniteTerminalCenter hβ T (u k) (ρ-T • probeMark hβ 0)
  let e := fun k=>‖ρ-ρ' k‖
  have he : Tendsto e atTop (𝓝 0) :=
    squeeze_zero (fun _=>norm_nonneg _) (fun k=>(hU k).le) hν
  have ha := tracks_floor (r:=fun _=>s) (fun _=>hs) tendsto_const_nhds
  let g := fun k=>|s-level k (a k)|
  have hg : Tendsto g atTop (𝓝 0) := by
    have e' := (ha.2.const_sub s).abs
    simpa only [g,sub_self,abs_zero] using e'
  let B := fun k=>(d:ℝ)*β^2/2*e k+(d:ℝ)*β^2/4*(e k*(2*‖ρ‖+e k))
  let E' := fun k=>B k+β^2*(d:ℝ)^2*(E+(e k+g k))^2/4
  have hB := (he.const_mul ((d:ℝ)*β^2/2)).add ((he.mul (he.const_add (2*‖ρ‖))).const_mul ((d:ℝ)*β^2/4))
  simp only [mul_zero,zero_add,add_zero] at hB
  have hE' := hB.add (((((he.add hg).const_add E).pow 2).const_mul (β^2*(d:ℝ)^2)).div_const 4)
  simp only [zero_mul,mul_zero,zero_add,add_zero] at hE'
  change Tendsto E' atTop (𝓝 (β^2*(d:ℝ)^2*E^2/4)) at hE'
  let L := fun k=>
    let t := cloneOriginalUniformCut k (b k) T
    let w := clonePhysicalGroupWeight d (b k+1) (level k (a k)) t (cloneOriginalUniformCutMass α k (b k))
    let R := cloneCompensatorSlope d (b k+1) β (level k (a k)) (probeMark hβ 0) (ρ' k) t
    ∑ j∈Finset.range (b k+2),levelFee (w j) (R j)
  let ω := fun n : ℕ=>(Real.sqrt (n:ℝ))⁻¹
  have hω : Tendsto ω atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply clone_group_n_first_limit_wall (P:=fun n=>
    ∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K₀ D E word g ∂disorder n)
    (PositivePrior:=fun n=>cloneFreeGroup n (Fin d) Γ β (cloneExactGroupWindow β D E)≠0)
    (L:=L) (θ:=θ) (c:=θ^2/2) hZ hPred hE' hω _ δ hδ
  intro k
  have hma := clone_original_floor_mesh_closed hs hT hsT k
  have hbase := clone_primal_marked_group_cut_baseline_upper (α:=α) hΓ hβ hT hqT hα d k K₀ ρ
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn hp
  have hn':0<n := hn
  have f := clone_primal_marked_retargeted_pressure (θ:=θ) hΓ hβ hn' hd hE k (b k) (a k)
    hma.1 hma.2 K₀ ρ hρ (u k) word α hp
  let cost := (d:ℝ)*(β^2/4)*((∑ j∈Finset.range (b k),slabMass α k j*squareStep k j)+
    ‖ρ‖^2-level k (b k)^2)
  change _≤(n:ℝ)*((d:ℝ)*heatTower (w k) (fun _=>r k) (b k) (F k) 0-cost+θ*P k+θ^2/2+B k)+
    Real.sqrt n*L k+(n:ℝ)*β^2*(d:ℝ)^2*(E+(e k+g k))^2/4 at f
  change (d:ℝ)*heatTower (w k) (fun _=>r k) (b k) (F k) 0-cost≤
    clonePrimalMarkedScalarReference Γ β d K₀ ρ α k+(d:ℝ)*2*heatModulus (r k) at hbase
  have hbase' : (d:ℝ)*heatTower (w k) (fun _=>r k) (b k) (F k) 0-cost≤Z k :=
    hbase.trans_eq (by unfold Z; ring)
  have heq : (n:ℝ)*(L k*ω n)=Real.sqrt n*L k := by
    have hS := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
    have hS₀ : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn')
    unfold ω
    calc
      _ = L k*(Real.sqrt (n:ℝ))^2*(Real.sqrt (n:ℝ))⁻¹ := by rw [hS]; ring
      _ = _ := by field_simp [hS₀.ne']
  have hmul := mul_le_mul_of_nonneg_left hbase' (Nat.cast_nonneg n : (0:ℝ)≤n)
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by exact_mod_cast hn')
  unfold E'
  nlinarith only [f,hmul,heq]

end SK
end
end
#print axioms SK.clone_primal_marked_retained_pressure_limit
