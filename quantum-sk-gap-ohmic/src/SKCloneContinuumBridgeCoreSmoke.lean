module
public import SKCloneGroupNestedReadSmoke
public import SKTBackward
public import SKTMinimum
public import SKGridContact
public import SKClonePhysicalGroupCoreSmoke
public import SKCloneOriginalSplitReadCoreSmoke
public import SKCloneOriginalFiniteTestedPrice
public import SKCloneGroupPhysicalApproximationSmoke

/- BEGIN EXACT SOURCE SKCloneOriginalUnitCutKernel.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical
namespace SK

/-- On an exact physical mass-one short cell, the normalized
original terminal law is preserved for every permitted loop
test, not just its scalar log partition or first moment. -/
theorem clone_original_unit_cut_kernel {Γ β q T : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (hq : q≤T) (x : ℝ)
    (hF : Measurable (printedScalarTerminal Γ β X T)) :
    (cloneScalarGaussianStep (printedScalarTerminal Γ β X T) hF 1 (cutSigma β q T) x).bind
      (cloneOriginalTerminalKernel hΓ hβ X T) =
      cloneOriginalTerminalKernel hΓ hβ X q x := by
  let F := printedScalarTerminal Γ β X T
  let f (z : ℝ) := x+cutSigma β q T*z
  have hf : MeasurePreserving f (gaussianReal 0 1) (gaussianReal x (lastVarianceClock β q T)) :=
    gap_step_law β x hq
  change (((gaussianReal 0 1).tilted (fun z=>1*F (f z))).map f).bind
    (cloneOriginalTerminalKernel hΓ hβ X T) = _
  simp only [one_mul]
  rw [clone_tilted_crop_map hf hF]
  have e : lastVarianceClock β q T=
      ⟨β^2*(T-q),mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq)⟩ := by
    apply NNReal.eq
    unfold lastVarianceClock
    rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq))]
    rfl
  rw [e]
  exact clone_original_terminal_actual_mass_one hΓ hβ X hq x

theorem clone_original_unit_cut_product {Γ β q T : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (hq : q≤T) (d : ℕ) {C : ℝ} (hF : controlledLog C (printedScalarTerminal Γ β X T)) :
    let K := cloneScalarGaussianStep (printedScalarTerminal Γ β X T) hF.1 1 (cutSigma β q T)
    let hk : IsMarkovKernel K := clone_scalar_gaussian_step_markov hF.1
      (fun y=>(hF.2 y).trans_eq (add_comm _ _)) 1 (cutSigma β q T)
    letI := hk
    (cloneGroupSpinKernel (I:=Fin d) hΓ hβ X T) ∘ₖ clonePiKernel (fun _ : Fin d=>K) =
      cloneGroupSpinKernel (I:=Fin d) hΓ hβ X q := by
  intro K hk
  have h (x : ℝ) : (cloneOriginalTerminalKernel hΓ hβ X T ∘ₖ K) x =
      cloneOriginalTerminalKernel hΓ hβ X q x :=
    clone_original_unit_cut_kernel hΓ hβ X hq x hF.1
  unfold cloneGroupSpinKernel
  rw [clone_pi_kernel_comp]
  ext y S hS
  change (Measure.pi (fun i : Fin d=>(cloneOriginalTerminalKernel hΓ hβ X T ∘ₖ K) (y i))) S =
    (Measure.pi (fun i : Fin d=>cloneOriginalTerminalKernel hΓ hβ X q (y i))) S
  exact congrArg (fun μ : Fin d→Measure (History 1)=>Measure.pi μ S)
    (funext fun i=>h (y i))


end SK
end
end
#print axioms SK.clone_original_unit_cut_kernel
#print axioms SK.clone_original_unit_cut_product

/- END EXACT SOURCE SKCloneOriginalUnitCutKernel.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalContinuumBaseline.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical
namespace SK

def cloneOriginalScalarGroupReference (Γ β : ℝ) (d : ℕ) (ρ : Kern)
    (α : Measure ↥Band) (k : ℕ) : ℝ :=
  (d:ℝ)*(scalarPrice Γ β ((β^2/2) • ρ) α k-β^2/4*‖ρ‖^2)

/-- The scalar reference value for the actual zero-test group
tends to d times the original uncorrected pressure at the same
physical contact. This reuses the exact scalar contact rather
than postulating a pressure normalization from the group read. -/
theorem clone_original_continuum_reference_contact {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (d : ℕ) (ρ : Kern) {α : Measure ↥Band} [IsProbabilityMeasure α]
    (hα : ∀ᵐ z ∂α,0≤z.val)
    (hF : continuumPrice Γ β ((β^2/2) • ρ) α=physicalF Γ β ((β^2/2) • ρ))
    (hP : contactValue β (physicalF Γ β) 0 ρ=envelope β (physicalF Γ β) 0) :
    Tendsto (cloneOriginalScalarGroupReference Γ β d ρ α) atTop
      (𝓝 ((d:ℝ)*envelope β (physicalF Γ β) 0)) := by
  have hX : shiftedMark (β^2/4) 0 ρ=(β^2/2) • ρ := by
    unfold shiftedMark
    rw [zero_add,show 2*(β^2/4)=β^2/2 by ring]
  rw [contactValue,hX] at hP
  have h := ((continuum_price hΓ hβ ((β^2/2) • ρ) hα).sub_const
    (β^2/4*‖ρ‖^2)).const_mul (d:ℝ)
  rw [hF,hP] at h
  exact h

theorem clone_original_continuum_selected_contact {Γ β γ : ℝ} {N : ℕ→ℕ} {v : ℕ→ℕ→ℝ}
    {ν : ProbabilityMeasure ReplicaTape} (hΓ : 0≤Γ) (hβ : 0<β) (hγ : γ<1/2)
    (d : ℕ) (ρ : Kern) (hopt : ρ∈optimizerSet β (physicalF Γ β) 0)
    (hSelected : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 ρ) N v ν)
    (hα : ∀ᵐ z ∂overlapMarginal ν,0≤z.val)
    (hP : contactValue β (physicalF Γ β) 0 ρ=envelope β (physicalF Γ β) 0) :
    Tendsto (cloneOriginalScalarGroupReference Γ β d ρ (overlapMarginal ν)) atTop
      (𝓝 ((d:ℝ)*envelope β (physicalF Γ β) 0)) := by
  have hF := (selected_minimum hΓ hβ hγ hopt hSelected).1
  have hX : shiftedMark (β^2/4) 0 ρ=(β^2/2) • ρ := by
    unfold shiftedMark
    rw [zero_add,show 2*(β^2/4)=β^2/2 by ring]
  rw [hX] at hF
  exact clone_original_continuum_reference_contact hΓ hβ d ρ hα hF hP

end SK
end
end
#print axioms SK.clone_original_continuum_reference_contact
#print axioms SK.clone_original_continuum_selected_contact

/- END EXACT SOURCE SKCloneOriginalContinuumBaseline.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalCutCostComparison.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

theorem clone_scalar_grid_square_nonnegative (k j : ℕ) : 0≤squareStep k j := by
  unfold squareStep
  exact sub_nonneg.mpr (pow_le_pow_left₀ (by unfold level; positivity)
    (level_mono k (Nat.le_succ j)) 2)

theorem clone_scalar_grid_square_telescopes (k a b : ℕ) :
    (∑ j∈Finset.range b,squareStep k (a+j)) =
      level k (a+b)^2-level k a^2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ,ih,squareStep]
    rw [show a+(b+1)=a+b+1 by omega]
    ring

theorem clone_scalar_reference_denominator_exact (β : ℝ) (α : Measure ↥Band) (k : ℕ) :
    denominatorSteps β α k =
      β^2/4*((∑ j∈Finset.range (k+1),slabMass α k j*squareStep k j)-1) := by
  rw [denominatorSteps,tower_affine (w:=slabMass α k) (fun _=>measureReal_nonneg)]
  have hs (j : ℕ) : slabMass α k j*Real.sqrt (β^2/2*squareStep k j)^2/2 =
      (β^2/4)*(slabMass α k j*squareStep k j) := by
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (clone_scalar_grid_square_nonnegative k j))]
    ring
  simp_rw [hs,← Finset.mul_sum]
  ring

/-- The actual physical compensation is no smaller than the
full scalar reference compensation after the same terminal
Hilbert-norm shift. In the physical cut, all remaining dynamic
and unit-mass time goes into the final term, which has the
favorable sign; no convergence estimate is needed for it. -/
theorem clone_original_cut_cost_not_below_reference (β : ℝ) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (ρ : Kern) (d k b : ℕ) (hb : b≤k+1) :
    (d:ℝ)*(denominatorSteps β α k+β^2/4*‖ρ‖^2) ≤
      (d:ℝ)*(β^2/4)*((∑ j∈Finset.range b,slabMass α k j*squareStep k j)+
        ‖ρ‖^2-level k b^2) := by
  let H := fun j=>slabMass α k j*squareStep k j
  let tail := k+1-b
  have hTop : level k (k+1)=1 := by
    unfold level
    rw [Nat.cast_add,Nat.cast_one,div_self (by positivity)]
  have hTail : (∑ j∈Finset.range tail,H (b+j))≤1-level k b^2 := by
    calc
      _ ≤ ∑ j∈Finset.range tail,squareStep k (b+j) :=
        Finset.sum_le_sum (fun j _=>mul_le_of_le_one_left
          (clone_scalar_grid_square_nonnegative k (b+j)) measureReal_le_one)
      _ = _ := by
        rw [clone_scalar_grid_square_telescopes]
        have hTotal : b+tail=k+1 := Nat.add_sub_of_le hb
        rw [hTotal,hTop,one_pow]
  have hTotal : b+tail=k+1 := Nat.add_sub_of_le hb
  have hAll : (∑ j∈Finset.range (k+1),H j)≤(∑ j∈Finset.range b,H j)+1-level k b^2 := by
    rw [← hTotal,Finset.sum_range_add]
    linarith only [hTail]
  rw [clone_scalar_reference_denominator_exact]
  change (d:ℝ)*(β^2/4*((∑ j∈Finset.range (k+1),H j)-1)+β^2/4*‖ρ‖^2) ≤
    (d:ℝ)*(β^2/4)*((∑ j∈Finset.range b,H j)+‖ρ‖^2-level k b^2)
  have e : (∑ j∈Finset.range (k+1),H j)-1+‖ρ‖^2≤
      (∑ j∈Finset.range b,H j)+‖ρ‖^2-level k b^2 := by linarith only [hAll]
  have hh := mul_le_mul_of_nonneg_left e (show 0≤(d:ℝ)*(β^2/4) by positivity)
  linarith only [hh]

end SK
end
end
#print axioms SK.clone_original_cut_cost_not_below_reference

/- END EXACT SOURCE SKCloneOriginalCutCostComparison.lean -/

/- BEGIN EXACT SOURCE SKCloneGroupExactPrefix.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {A J : Type} [Fintype A] [Fintype J]

set_option linter.unusedSectionVars false in
/-- The exact original finite Gaussian recursion only sees the
specified initial cells. This lets the actual physical clock be
cut into its two active scalar-driving pieces and final cell. -/
theorem clone_group_prefix_congr (F B : (A→ℝ)→ℝ) (l : ℕ)
    (U V : ℕ→A→J→ℝ) (w v : ℕ→ℝ)
    (hU : ∀ j<l,U j=V j) (hw : ∀ j<l,w j=v j) :
    cloneGroupBackward F l U w=cloneGroupBackward F l V v ∧
      cloneGroupRead F B l U w=cloneGroupRead F B l V v := by
  induction l generalizing U V w v with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    have eU : ∀ j<l,U (j+1)=V (j+1) := fun j hj=>hU (j+1) (by omega)
    have ew : ∀ j<l,shiftSeq w j=shiftSeq v j := fun j hj=>hw (j+1) (by omega)
    obtain ⟨hF,hB⟩ := ih (fun j=>U (j+1)) (fun j=>V (j+1)) (shiftSeq w) (shiftSeq v) eU ew
    have h₀ : cloneWindLinear U 0=cloneWindLinear V 0 := by
      funext z a
      unfold cloneWindLinear
      rw [hU 0 (Nat.succ_pos l)]
    have h₁ := hw 0 (Nat.succ_pos l)
    constructor
    · unfold cloneGroupBackward cloneGroupLogStep
      rw [hF,h₀,h₁]
    · unfold cloneGroupRead cloneGroupReadStep
      rw [hF,hB,h₀,h₁]

set_option linter.unusedSectionVars false in
/-- A final static zero-width cell adds no scalar bias and has
no effect on either the zero-tested price or the nested read. -/
theorem clone_group_zero_static_cell (F B : (A→ℝ)→ℝ) (U : ℕ→A→J→ℝ) (m : ℝ)
    (hU : U 0=0) :
    cloneGroupBackward F 1 U (fun _=>m)=F ∧
      cloneGroupRead F B 1 U (fun _=>m)=B := by
  have h : cloneWindLinear U 0=(fun _=>0) := by
    funext z a
    unfold cloneWindLinear
    simp [hU]
  constructor
  · funext x
    change logDraw (white J) m (fun z=>F (x+cloneWindLinear U 0 z))=F x
    rw [h]
    simp only [add_zero]
    by_cases h' : m=0
    · simp only [logDraw,if_pos h',integral_const,probReal_univ,one_smul]
    · simp only [logDraw,if_neg h',integral_const,probReal_univ,one_smul,Real.log_exp]
      exact mul_div_cancel_left₀ _ h'
  · funext x
    change cloneGroupReadStep U m F B x=B x
    unfold cloneGroupReadStep
    rw [h]
    simp only [add_zero,Measure.tilted,integral_const,probReal_univ,one_smul,
      div_self (Real.exp_pos _).ne',ENNReal.ofReal_one]
    rw [show (fun _ : J→ℝ=>(1:ℝ≥0∞)) = 1 from rfl,withDensity_one,probReal_univ,one_smul]

end SK
end
end
#print axioms SK.clone_group_prefix_congr
#print axioms SK.clone_group_zero_static_cell

/- END EXACT SOURCE SKCloneGroupExactPrefix.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalProjectedPriceStable.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical
namespace SK

variable {J V : Type} [Fintype J] [Fintype V]

private theorem clone_shifted_group_draw_le {P : Type} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] {F G : P→ℝ} (hF : lightLog μ F) (hG : lightLog μ G)
    {c m : ℝ} (hm : 0≤m) (h : ∀ p,F p≤G p+c) :
    logDraw μ m F≤logDraw μ m G+c := by
  have hJ : lightLog μ (fun p=>G p+c) := light_add hG (light_const _ _)
  have hl : logDraw μ m F≤logDraw μ m (fun p=>G p+c) := by
    by_cases e : m=0
    · simp only [logDraw,if_pos e]
      exact integral_mono (light_int hF) (light_int hJ) h
    simp only [logDraw,if_neg e]
    apply div_le_div_of_nonneg_right _ hm
    apply Real.log_le_log (integral_exp_pos (hF.2 m))
    exact integral_mono (hF.2 m) (hJ.2 m) (fun p=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h p) hm))
  calc
    _ ≤ _ := hl
    _ = logDraw μ m G+c := shift_draw hG m c

theorem clone_group_backward_terminal_shift {F G : (V→ℝ)→ℝ} {C D e : ℝ}
    (hF : cloneVecControlled C F) (hG : cloneVecControlled D G)
    (h : ∀ x,F x≤G x+e) (l : ℕ) (U : ℕ→V→J→ℝ) (w : ℕ→ℝ) (hw : ∀ j,0≤w j)
    (x : V→ℝ) :
    cloneGroupBackward F l U w x≤cloneGroupBackward G l U w x+e := by
  induction l generalizing U w x with
  | zero => exact h x
  | succ l ih =>
    let U' := fun j=>U (j+1)
    let w' := shiftSeq w
    have hw' (j : ℕ) : 0≤w' j := hw (j+1)
    obtain ⟨C',hF'⟩ := clone_group_backward_control hF l U' w' hw'
    obtain ⟨D',hG'⟩ := clone_group_backward_control hG l U' w' hw'
    exact clone_shifted_group_draw_le
      (clone_group_linear_step_light U 0 hF' x) (clone_group_linear_step_light U 0 hG' x)
      (hw 0) (fun z=>ih U' w' hw' (x+cloneWindLinear U 0 z))

/-- A finite-rank diagonal projection can be removed at fixed
physical mesh and test. The error is in the literal Markov
terminal mark only, and does not accumulate at every copy of
each Gaussian step. -/
theorem clone_original_projected_price_stable {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (X Y : Kern) (T θ : ℝ) {B : (V→History 1)→ℝ} (hB : Measurable B)
    (hb : ∀ p,|B p|≤1) (l : ℕ) (U : ℕ→V→J→ℝ) (w : ℕ→ℝ) (hw : ∀ j,0≤w j)
    (x : V→ℝ) :
    |cloneGroupBackward (cloneActualTerminalLog Γ β X T θ B) l U w x-
      cloneGroupBackward (cloneActualTerminalLog Γ β Y T θ B) l U w x|≤
      (Fintype.card V:ℝ)*‖X-Y‖ := by
  let F := cloneActualTerminalLog Γ β X T θ B
  let G := cloneActualTerminalLog Γ β Y T θ B
  obtain ⟨hmF,C,hF⟩ := clone_actual_terminal_test_control hΓ hβ X T θ hB hb
  obtain ⟨hmG,D,hG⟩ := clone_actual_terminal_test_control hΓ hβ Y T θ hB hb
  have f : cloneVecControlled C F := ⟨hmF,hF⟩
  have g : cloneVecControlled D G := ⟨hmG,hG⟩
  let e := (Fintype.card V:ℝ)*‖X-Y‖
  have cap (y : V→ℝ) : |F y-G y|≤e := clone_group_mark_log_stable hΓ hβ X Y T θ ⟨hB,1,hb⟩ y
  have u (y : V→ℝ) : F y≤G y+e := by linarith only [(abs_le.mp (cap y)).2]
  have v (y : V→ℝ) : G y≤F y+e := by linarith only [(abs_le.mp (cap y)).1]
  have h₀ := clone_group_backward_terminal_shift f g u l U w hw x
  have h₁ := clone_group_backward_terminal_shift g f v l U w hw x
  change |cloneGroupBackward F l U w x-cloneGroupBackward G l U w x|≤e
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁]

end SK
end
end
#print axioms SK.clone_original_projected_price_stable

/- END EXACT SOURCE SKCloneOriginalProjectedPriceStable.lean -/
