module
public import SKCloneOriginalPhysicalPredictedFiberSmoke
public import SKCloneAnnealedConstrainedTail

/- BEGIN EXACT SOURCE SKCloneOriginalRetargetedPressure.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n d : ℕ} {I W : Type} [Fintype I] [Fintype W]

/-- The actual original retained-center window is tested against
a finite-rank comparison without replacing the selected diagonal
or its physical terminal spin law. The resulting strong rank
error and small mismatch of split times are explicit. -/
theorem clone_original_retargeted_pressure {Γ β T s ε θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (hn : 0<n) (hd : 0<d) (hε : 0≤ε) (k b a : ℕ) (ha : a≤b) (hT : level k b≤T)
    (ρ : Kern) (hρ : positiveClock (ρ-T • probeMark hβ 0)) (u : I→ClockVector)
    (word : W→Fin d) (α : Measure ↥Band) [IsProbabilityMeasure α]
    (hE : cloneFreeGroup n (Fin d) Γ β
      (cloneExactGroupWindow β (cloneGroupTerminal d (probeMark hβ 0) ρ s) ε)≠0) :
    let P₀ := probeMark hβ 0
    let ρ' := cloneFiniteTerminalCenter hβ T u (ρ-T • P₀)
    let X := (β^2/2) • ρ
    let sₖ := level k a
    let t := cloneOriginalUniformCut k b T
    let w := clonePhysicalGroupWeight d (b+1) sₖ t (cloneOriginalUniformCutMass α k b)
    let R := cloneCompensatorSlope d (b+1) β sₖ P₀ ρ' t
    let q := level k b
    let Fq := printedScalarTerminal Γ β X q
    let r := width β k
    let w₀ := slabMass α k
    let w₁ := fun j=>w₀ (a+j)
    let P := pull r w₀ a (heatTower w₁ (fun _=>r) (b-a) Fq)
      (fun y=>∏ i,pull r w₁ (b-a) Fq
        (cloneOriginalSingleSpinRead hΓ hβ X q (cloneOriginalPerCopyWord β word i)) y) 0
    let cost := (d:ℝ)*(β^2/4)*((∑ j∈Finset.range b,slabMass α k j*squareStep k j)+‖ρ‖^2-q^2)
    let e := ‖ρ-ρ'‖
    let Δ := (d:ℝ)*β^2/2*e+(d:ℝ)*β^2/4*(e*(2*‖ρ‖+e))
    (n:ℝ)*(∫ g,cloneRestrictedSamplePressure Γ β θ (cloneGroupTerminal d P₀ ρ s) ε word g ∂disorder n)
      ≤ (n:ℝ)*((d:ℝ)*heatTower w₀ (fun _=>r) b Fq 0-cost+θ*P+θ^2/2+Δ)+
        Real.sqrt n*(∑ j∈Finset.range (b+2),levelFee (w j) (R j))+
        (n:ℝ)*β^2*(d:ℝ)^2*(ε+(e+|s-sₖ|))^2/4 := by
  intro P₀ ρ' X sₖ t w R q Fq r w₀ w₁ P cost e Δ
  let U := clonePhysicalStaticDriver (d:=d) (cloneOriginalCommonWidth β sₖ t) (cloneOriginalPrivateWidth β sₖ t)
  let B := clonePhysicalTerminalMonomial β word
  let Fθ := cloneActualTerminalLog Γ β X T θ B
  let F := cloneActualTerminalLog Γ β X T 0 B
  let K := cloneGroupSpinKernel (I:=Fin d) hΓ hβ X T
  let Z := fun y=>∫ p,B p ∂K y
  let D := cloneGroupTerminal d P₀ ρ s
  let D' := cloneGroupTerminal d P₀ ρ' sₖ
  let ε' := ε+(e+|s-sₖ|)
  let X' := (β^2/2) • ρ'
  have he : 0≤ε' := by unfold ε' e; positivity
  have win : cloneExactGroupWindow (n:=n) β D ε⊆cloneExactGroupWindow β D' ε' :=
    clone_original_group_center_retarget P₀ ρ ρ' (clone_static_probe_unit hβ) s sₖ ε
  have hE' : cloneFreeGroup n (Fin d) Γ β (cloneExactGroupWindow β D' ε')≠0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hE).trans_le (measure_mono win))
  have hWin := integral_mono
    ((clone_restricted_sample_ltwo hΓ hβ hn D ε θ word hE).integrable (by norm_num))
    ((clone_restricted_sample_ltwo hΓ hβ hn D' ε' θ word hE').integrable (by norm_num))
    (clone_restricted_pressure_window_le hΓ hβ hn word win hE)
  have hClock := clone_original_uniform_cut_clock k b a T ha hT
  have ht : t 0=0 := hClock.1
  have ha' : t a=sₖ := hClock.2.1
  have hTb : t (b+1)=T := hClock.2.2.1
  have hTb' : t (b+2)=T := hClock.2.2.2.1
  have hm : Monotone t := hClock.2.2.2.2
  have hs : 0≤sₖ := by unfold sₖ level; positivity
  have hST : sₖ≤t (b+1) := ha'.symm.le.trans (hm (by omega))
  have hL : t (b+1+1)=t (b+1) := hTb'.trans hTb.symm
  have hA' := clone_original_uniform_cut_mass (α:=α) k b
  have hw := clone_physical_group_weight_bounds d (b+1) hd sₖ t _ hA'.1 hA'.2 hm
  have hF₀ := clone_finite_physical_group_price (θ:=θ) hΓ hβ hs he hn (b+1) t
    ht hm hST hL u hρ word w (fun j=>(hw.1 j).1) (fun j=>(hw.1 j).2) (fun j=>hw.2 (Nat.le_succ j))
  simp only [hTb] at hF₀
  have hF₁ := hF₀ hE'
  let cost' := ∑ j∈Finset.range (b+2),w j*(R j)^2/2
  change (n:ℝ)*(∫ g,cloneRestrictedSamplePressure Γ β θ D' ε' word g ∂disorder n) ≤
    (n:ℝ)*(cloneGroupBackward (cloneActualTerminalLog Γ β X' T θ B) (b+2) U w 0-cost')+
    Real.sqrt n*(∑ j∈Finset.range (b+2),levelFee (w j) (R j))+(n:ℝ)*β^2*(d:ℝ)^2*ε'^2/4 at hF₁
  have hP := clone_original_per_copy_word β word
  have hBm : Measurable B := by
    unfold B
    rw [hP.2.2]
    exact Finset.measurable_fun_prod _ (fun i _=>(hP.1 i).comp (measurable_pi_apply i))
  have hBc (p : Fin d→History 1) : |B p|≤1 := by
    unfold B
    rw [hP.2.2,Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>hP.2.1 i (p i))
  have hB : Tame B := ⟨hBm,1,hBc⟩
  have hM := clone_original_projected_price_stable hΓ hβ X X' T θ hBm hBc (b+2) U w
    (fun j=>(hw.1 j).1) 0
  have hX : ‖X-X'‖=β^2/2*e := by
    dsimp only [X,X',e]
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤β^2/2)]
  rw [hX,Fintype.card_fin] at hM
  have hCost := clone_original_uniform_cost_retarget (α:=α) (β:=β) (k:=k) hd ha P₀ ρ ρ'
    (clone_static_probe_unit hβ) hT (clone_static_terminal_norm_floor hβ ρ hρ)
    (clone_finite_center_norm hβ u hρ)
  have hCost₀ := clone_original_uniform_cut_exact_cost (α:=α) (β:=β) d k b a hd ha
    P₀ ρ (clone_static_probe_unit hβ) hT (clone_static_terminal_norm_floor hβ ρ hρ)
  let cost₀ := ∑ j∈Finset.range (b+2),w j*
    (cloneCompensatorSlope d (b+1) β sₖ P₀ ρ t j)^2/2
  change cost₀=cost at hCost₀
  change |cost₀-cost'|≤(d:ℝ)*β^2/4*(e*(2*‖ρ‖+e)) at hCost
  rw [hCost₀] at hCost
  have qF : controlledLog |printedScalarTerminal Γ β X T 0| (printedScalarTerminal Γ β X T) := by
    refine ⟨(continuous_iff_continuousAt.mpr fun y=>
      (scalar_terminal_actual_mean hΓ hβ X T y).continuousAt).measurable,fun y=>?_⟩
    rw [add_comm]
    exact terminal_linear hΓ hβ X T y
  have hF : cloneVecControlled ((d:ℝ)*|printedScalarTerminal Γ β X T 0|) F := by
    rw [show F=fun y=>∑ i,printedScalarTerminal Γ β X T (y i) from
      funext (clone_actual_terminal_log_zero hΓ hβ X T B)]
    exact clone_separable_vector_control qF
  have hZ : Tame Z := by
    refine ⟨(hBm.stronglyMeasurable.integral_kernel (κ:=K)).measurable,1,fun y=>?_⟩
    have := IsMarkovKernel.isProbabilityMeasure (κ:=K) y
    change |∫ p,B p ∂K y|≤1
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C:=1)
      (ae_of_all _ (fun p=>by rw [Real.norm_eq_abs]; exact hBc p))).trans_eq (by simp)
  have ePred := clone_original_uniform_split_predictor hΓ hβ d k b a hd ha hT X _ hP.1 hP.2.1 α
  rw [← hP.2.2] at ePred
  change cloneGroupBackward F (b+2) U w 0=(d:ℝ)*heatTower w₀ (fun _=>r) b Fq 0 ∧
    cloneGroupRead F Z (b+2) U w 0=P at ePred
  let η := cloneGroupBiasMarch hF (b+2) U w (fun j=>(hw.1 j).1)
  have hInt : Integrable B ((K ∘ₖ η) 0) := tame_int hB
  have read : (∫ p,B p ∂(K ∘ₖ η) 0)=P := by
    rw [Kernel.integral_comp hInt]
    exact (clone_group_read_march hF hZ (b+2) U w (fun j=>(hw.1 j).1) 0).symm.trans ePred.2
  have qBound := (clone_actual_group_read_bound hΓ hβ X T θ hBm hBc hF (b+2) U w hw.1 0).2
  change cloneGroupBackward Fθ (b+2) U w 0-cloneGroupBackward F (b+2) U w 0≤
    θ*(∫ p,B p ∂(K ∘ₖ η) 0)+θ^2/2 at qBound
  rw [read,ePred.1] at qBound
  have hNumer : cloneGroupBackward (cloneActualTerminalLog Γ β X' T θ B) (b+2) U w 0-cost'≤
      (d:ℝ)*heatTower w₀ (fun _=>r) b Fq 0-cost+θ*P+θ^2/2+Δ := by
    change |cloneGroupBackward Fθ (b+2) U w 0-
      cloneGroupBackward (cloneActualTerminalLog Γ β X' T θ B) (b+2) U w 0|≤_ at hM
    unfold Δ
    linarith only [qBound,(abs_le.mp hM).1,(abs_le.mp hCost).2]
  have eN := mul_le_mul_of_nonneg_left hNumer (Nat.cast_nonneg n)
  exact (mul_le_mul_of_nonneg_left hWin (Nat.cast_nonneg _)).trans
    (hF₁.trans (add_le_add (add_le_add eN le_rfl) le_rfl))

end SK
end
end
#print axioms SK.clone_original_retargeted_pressure

/- END EXACT SOURCE SKCloneOriginalRetargetedPressure.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalSignedGroupTail.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β θ : ℝ}

theorem clone_actual_group_weighted_tail (hΓ : 0≤Γ) (hβ : 0<β)
    (g : Sample n) (r : W→R) (b : ℝ) {E U : Set (R→History n)} (hE : MeasurableSet E)
    (hU : MeasurableSet U) (hSign : ∀ p∈U,θ*b≤θ*clone_original_actual_empirical_moment β r p) :
    Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β) (E∩U) ≤
      ENNReal.ofReal (Real.exp (-(n:ℝ)*θ*b)) *
        (ENNReal.ofReal (((markedZ Γ β 0 g)^Fintype.card R)⁻¹) *
          cloneActualGroupPartition Γ β θ g r E) := by
  let ν := Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)
  let f := fun p : R→History n=>ENNReal.ofReal (Real.exp ((n:ℝ)*θ*clone_original_actual_empirical_moment β r p))
  let q := ENNReal.ofReal (Real.exp (-(n:ℝ)*θ*b))
  calc
    ν (E∩U) = ∫⁻ p in E∩U, (1:ℝ≥0∞) ∂ν := by simp
    _ ≤ ∫⁻ p in E∩U, q*f p ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hE.inter hU)] with p hp
      rw [show (1:ℝ≥0∞)=ENNReal.ofReal (Real.exp 0) by simp]
      unfold q f
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left (hSign p hp.2) (Nat.cast_nonneg n : (0:ℝ)≤n)]))
    _ ≤ ∫⁻ p in E, q*f p ∂ν := lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
    _ = _ := by
      rw [lintegral_const_mul' q f (ENNReal.ofReal_ne_top)]
      unfold f ν
      rw [clone_actual_group_normalized_test hΓ hβ g r θ hE]

theorem clone_original_signed_sample_gap (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (r : W→R) (D : R×R→Kern) (ε b η : ℝ) (g : Sample n)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0)
    {U : Set (R→History n)} (hU : MeasurableSet U)
    (hSign : ∀ p∈U,θ*b≤θ*clone_original_actual_empirical_moment β r p)
    (hGap : cloneRestrictedSamplePressure Γ β θ D ε r g -
      (Fintype.card R:ℝ)*samplePressure Γ β 1 0 g 0-θ*b≤-η) :
    Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β) (cloneExactGroupWindow β D ε∩U) ≤
      ENNReal.ofReal (Real.exp (-(n:ℝ)*η)) := by
  have hZ : 0<markedZ Γ β 0 g := volume_pos hΓ hβ 1 0 0 g
  have hd : ((markedZ Γ β 0 g)^Fintype.card R)⁻¹ =
      Real.exp (-(n:ℝ)*((Fintype.card R:ℝ)*samplePressure Γ β 1 0 g 0)) := by
    unfold samplePressure
    change ((markedZ Γ β 0 g)^Fintype.card R)⁻¹ =
      Real.exp (-(n:ℝ)*((Fintype.card R:ℝ)*(Real.log (markedZ Γ β 0 g)/(n:ℝ))))
    rw [show -(n:ℝ)*((Fintype.card R:ℝ)*(Real.log (markedZ Γ β 0 g)/(n:ℝ))) =
      -((Fintype.card R:ℝ)*Real.log (markedZ Γ β 0 g)) by
        have h : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
        field_simp,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log hZ]
  have he := clone_actual_group_weighted_tail hΓ hβ g r b
    (clone_exact_group_window_meas β D ε) hU hSign
  rw [clone_restricted_partition_enreal hΓ hβ hn D ε θ r hE g,hd,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add] at he
  refine he.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  nlinarith only [mul_le_mul_of_nonneg_left hGap (Nat.cast_nonneg n : (0:ℝ)≤n)]

end SK
end
end
#print axioms SK.clone_actual_group_weighted_tail
#print axioms SK.clone_original_signed_sample_gap

/- END EXACT SOURCE SKCloneOriginalSignedGroupTail.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalSignedAnnealedFiber.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β θ : ℝ}

/-- Uniform original quenched pressure gap excludes either
signed physical moment tail under the true common disorder. -/
theorem clone_original_signed_annealed_fiber_tail (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (r : W→R) (D : R×R→Kern) (ε b η : ℝ) {τ : ℝ} (hτ : 0<τ)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0)
    {U : Set (R→History n)} (hU : MeasurableSet U)
    (hSign : ∀ p∈U,θ*b≤θ*clone_original_actual_empirical_moment β r p) :
    let F := cloneRestrictedSamplePressure (n:=n) Γ β θ D ε r
    let f := fun g : Sample n=>samplePressure Γ β 1 0 g 0
    let B := cloneExactGroupWindow β D ε ∩ U
    (∫ g,F g ∂disorder n)-(Fintype.card R:ℝ)*(∫ g,f g ∂disorder n)-θ*b+
      ((Fintype.card R:ℝ)+1)*τ≤-η →
    (∫ g : Sample n,
      (Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)).real B ∂disorder n) ≤
      Real.exp (-(n:ℝ)*η) + ((Fintype.card R:ℝ)^2+1)*β^2/(n:ℝ)/τ^2 := by
  intro F f B hGap
  let A₁ := {g : Sample n | τ≤|F g-∫ x,F x ∂disorder n|}
  let A₀ := {g : Sample n | τ≤|f g-∫ x,f x ∂disorder n|}
  let A := A₁ ∪ A₀
  let c := Real.exp (-(n:ℝ)*η)
  have hm := clone_restricted_sample_meas hΓ hβ hn D ε θ r hE
  have hf : Measurable f := ((volume_meas hΓ hβ n 1 0 0).log).div_const _
  have hA₁ : MeasurableSet A₁ := measurableSet_le measurable_const ((hm.sub measurable_const).abs)
  have hA₀ : MeasurableSet A₀ := measurableSet_le measurable_const ((hf.sub measurable_const).abs)
  have hA : MeasurableSet A := hA₁.union hA₀
  have hB : MeasurableSet B := (clone_exact_group_window_meas β D ε).inter
    hU
  let p (g : Sample n) := (Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)).real B
  have hpM : Measurable p := by
    have h := clone_site_actual_product_measure_meas (R:=R) (n:=n) hΓ hβ 0 0
    unfold p Measure.real
    simp_rw [← clone_marked_zero_exact hΓ hβ] 
    exact ((Measure.measurable_coe hB).comp h).ennreal_toReal
  have hp1 (g : Sample n) : p g≤1 := by
    have hν := gibbs_probability (energy g) hΓ hβ.le
    have hν' : ∀ _ : R,IsProbabilityMeasure (gibbsLoops (energy g) Γ β) := fun _=>hν
    exact measureReal_le_one
  have hpI : Integrable p (disorder n) := (integrable_const (1:ℝ)).mono' hpM.aestronglyMeasurable
    (ae_of_all _ (fun g=>by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg];exact hp1 g))
  have hGood (g : Sample n) (hg : g∉A) : p g≤c := by
    have h₁ : |F g-∫ x,F x ∂disorder n|<τ := lt_of_not_ge (fun p=>hg (Or.inl p))
    have h₀ : |f g-∫ x,f x ∂disorder n|<τ := lt_of_not_ge (fun p=>hg (Or.inr p))
    have hG : F g-(Fintype.card R:ℝ)* f g-θ*b≤-η := by
      have hL := (abs_lt.mp h₀).1
      have hR := (abs_lt.mp h₁).2
      have hd : 0≤(Fintype.card R:ℝ) := Nat.cast_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left hL.le hd,hR,hGap]
    have hν := gibbs_probability (energy g) hΓ hβ.le
    have hν' : ∀ _ : R,IsProbabilityMeasure (gibbsLoops (energy g) Γ β) := fun _=>hν
    unfold p c Measure.real
    exact ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mp
      (clone_original_signed_sample_gap (θ:=θ) hΓ hβ hn r D ε b η g hE hU hSign hG))
  have hpBound (g : Sample n) : p g≤c+A.indicator (fun _=>(1:ℝ)) g := by
    by_cases h : g∈A
    · rw [indicator_of_mem h]
      exact (hp1 g).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [indicator_of_notMem h,add_zero]
      exact hGood g h
  have he : (∫ g,p g ∂disorder n)≤c+(disorder n).real A := by
    have hi : Integrable (fun g : Sample n=>c+A.indicator (fun _=>(1:ℝ)) g) (disorder n) := (integrable_const c).add ((integrable_const (1:ℝ)).indicator hA)
    have he := integral_mono hpI hi hpBound
    rw [integral_add (f:=fun _=>c) (g:=A.indicator (fun _=>(1:ℝ))) (integrable_const _)
      ((integrable_const _).indicator hA),integral_const,probReal_univ,one_smul,
      integral_indicator_const _ hA,smul_eq_mul,mul_one] at he
    exact he
  refine he.trans (add_le_add (show c≤Real.exp (-(n:ℝ)*η) from le_rfl) ?_)
  have hb₁ := clone_restricted_pressure_chebyshev hΓ hβ hn D ε θ r hτ hE
  have hb₀ := clone_squared_markov ((volume_ltwo hΓ hβ n 1 0 0).sub (memLp_const _)) hτ
    (finite_variance hΓ hβ hn 0 0)
  have ha := (measureReal_union_le A₁ A₀).trans (add_le_add hb₁ hb₀)
  exact ha.trans_eq (by ring)

end SK
end
end
#print axioms SK.clone_original_signed_annealed_fiber_tail

/- END EXACT SOURCE SKCloneOriginalSignedAnnealedFiber.lean -/

/- BEGIN EXACT SOURCE SKCloneLiteralContinuationGrid.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β s : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

private theorem clone_scalar_pull_mass_congr {w v : ℕ→ℝ} (r : ℝ) (l : ℕ)
    (F G : ℝ→ℝ) (h : ∀ j<l,w j=v j) : pull r w l F G=pull r v l F G := by
  induction l generalizing F G with
  | zero => rfl
  | succ l ih =>
    change pull r w l (massStep (w l) r F) (transportCell F (w l) r G)=
      pull r v l (massStep (v l) r F) (transportCell F (v l) r G)
    rw [h l (by omega)]
    exact ih _ _ (fun j hj=>h j (by omega))

set_option linter.unusedSectionVars false in
/-- The suffix produced by deleting a literal original prefix
is exactly the Pass12 rescaled suffix, including the precise
real increment law and mass convention. -/
theorem clone_original_full_suffix_read_grid (hβ : 0<β) (F G : ℝ→ℝ)
    (k a : ℕ) (ha : a≤k) :
    pull (width β k) (fun j=>slabMass α k (a+j)) (k+1-a) F G=
      cloneActualFullSuffixRead β α F G (level k a) (k-a) := by
  unfold cloneActualFullSuffixRead
  have h : k=a+(k-a) := by omega
  rw [aligned_width hβ h,show k+1-a=k-a+1 by omega]
  apply clone_scalar_pull_mass_congr
  intro j hj
  exact (congrArg (slabMass α k) (Nat.add_comm a j)).trans (aligned_mass α h j hj)

set_option linter.unusedSectionVars false in
/-- The literal original common-prefix scalar read really is the
expectation against the existing actual Pass12 forward marginal,
not a separate independently chosen bias law. -/
theorem clone_original_full_prefix_bias (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (k a : ℕ) {B : ℝ→ℝ} (hB : Tame B) :
    pull (width β k) (slabMass α k) a (trailing Γ β X α k a) B 0 =
      ∫ y,B y ∂(forwardGrid hΓ hβ X α k a).toMeasure := by
  obtain ⟨C,hF⟩ := trailing_control (α:=α) hΓ hβ X k a
  change _=∫ y,B y ∂march (slabMass α k) (width β k) a (trailing Γ β X α k a)
  exact (march_pull hF (fun _=>measureReal_nonneg) (width β k) a hB).symm

/-- One actual continuum one-site conditional law follows the
literal original full suffix, and the picked split marginal is
the checked Pass12 one. Every measurable bounded one-loop test
is simultaneously covered. -/
theorem clone_original_actual_continuation_grid (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (hs : s∈Ico (0:ℝ) 1) :
    let F := printedScalarTerminal Γ β X 1
    let G := fun B=>cloneOriginalSingleSpinRead hΓ hβ X 1 B
    let a := fun k=>clockIndex k s
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      ∀ ε>0,∀ᶠ k in atTop,∀ y (B : History 1→ℝ),Measurable B→(∀ p,|B p|≤1)→
        |pull (width β k) (fun j=>slabMass α k (a k+j)) (k+1-a k) F (G B) y-
          (∫ p,B p ∂L y)|<ε := by
  intro F G a
  have hTrack := tracks_floor (r:=fun _=>s) (fun _=>⟨hs.1,hs.2.le⟩) tendsto_const_nhds
  have hLen := clone_original_floor_suffix_length hs
  have a_le (k : ℕ) : a k≤k := by
    change clockIndex k s≤k
    have h := inner_index k hs
    omega
  have := free_prob hΓ hβ 1
  obtain ⟨C,hC⟩ := (local_tilt_tame β X 1).2
  have h := clone_actual_continuum_conditional_kernel (μ:=freeLoops 1 Γ β) (α:=α) (β:=β)
    (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1 (mean_abs β (0:Fin 1)) hC (β^2*1)
    hTrack.2 hLen
  obtain ⟨L,hL,hAll⟩ := h
  refine ⟨L,hL,fun ε he=>?_⟩
  filter_upwards [hAll ε he] with k hk y B hB hc
  rw [clone_original_full_suffix_read_grid hβ F (G B) k (a k) (a_le k)]
  exact hk y B hB hc

end SK
end
end
#print axioms SK.clone_original_full_suffix_read_grid
#print axioms SK.clone_original_full_prefix_bias
#print axioms SK.clone_original_actual_continuation_grid

/- END EXACT SOURCE SKCloneLiteralContinuationGrid.lean -/
