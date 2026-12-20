module
public import SKCloneGroupTreeRegular
public import SKCloneTiltDrawSandwich
public import SKCloneActualGaussianForward
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import SKCloneSplitForwardKernel
public import SKCloneActualTerminalControl

/- BEGIN EXACT SOURCE SKCloneGroupPredictionRecursion.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {J V : Type} [Fintype J] [Fintype V]

def cloneGroupReadStep (U : ℕ→V→J→ℝ) (m : ℝ) (F B : (V→ℝ)→ℝ) (x : V→ℝ) : ℝ :=
  ∫ z,B (x+cloneWindLinear U 0 z) ∂
    (white J).tilted (fun z=>m*F (x+cloneWindLinear U 0 z))

set_option linter.unusedSectionVars false in
theorem clone_group_read_step_meas (U : ℕ→V→J→ℝ) (m : ℝ)
    {F B : (V→ℝ)→ℝ} (hF : Measurable F) (hB : Measurable B) :
    Measurable (cloneGroupReadStep U m F B) := by
  have hMove : Measurable (fun p : (V→ℝ)×(J→ℝ)=>p.1+cloneWindLinear U 0 p.2) := by
    apply measurable_pi_lambda
    intro v
    exact ((measurable_pi_apply v).comp measurable_fst).add
        ((light_wind (U 0 v)).1.comp measurable_snd)
  have hW := ((measurable_const (a:=m)).mul (hF.comp hMove)).exp
  have hN := hW.mul (hB.comp hMove)
  have e (x : V→ℝ) : cloneGroupReadStep U m F B x =
      (∫ z,Real.exp (m*F (x+cloneWindLinear U 0 z))*B (x+cloneWindLinear U 0 z) ∂white J)/
      (∫ z,Real.exp (m*F (x+cloneWindLinear U 0 z)) ∂white J) := by
    unfold cloneGroupReadStep
    rw [integral_tilted,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by simp [smul_eq_mul,div_eq_mul_inv,mul_right_comm])
  rw [show cloneGroupReadStep U m F B =
    (fun x=>(∫ z,Real.exp (m*F (x+cloneWindLinear U 0 z))*B (x+cloneWindLinear U 0 z) ∂white J)/
      (∫ z,Real.exp (m*F (x+cloneWindLinear U 0 z)) ∂white J)) from funext e]
  exact hN.stronglyMeasurable.integral_prod_right.measurable.div
    hW.stronglyMeasurable.integral_prod_right.measurable

theorem clone_group_read_step_tame (U : ℕ→V→J→ℝ) (m : ℝ)
    {F B : (V→ℝ)→ℝ} {C : ℝ} (hF : cloneVecControlled C F) (hB : Tame B) :
    Tame (cloneGroupReadStep U m F B) := by
  obtain ⟨D,hD⟩ := hB.2
  refine ⟨clone_group_read_step_meas U m hF.1 hB.1,D,fun x=>?_⟩
  have f := clone_group_linear_step_light U 0 hF x
  let μ := (white J).tilted (fun z=>m*F (x+cloneWindLinear U 0 z))
  have : IsProbabilityMeasure μ := by
    dsimp only [μ]
    rw [← clone_logTilt_exact_actual f m]
    exact tilt_normal f m
  change |∫ z,B (x+cloneWindLinear U 0 z) ∂μ|≤D
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C:=D)
    (ae_of_all _ fun z=>by rw [Real.norm_eq_abs];exact hD _)).trans_eq (by simp)

def cloneGroupRead (F B : (V→ℝ)→ℝ) :
    ℕ→(ℕ→V→J→ℝ)→(ℕ→ℝ)→(V→ℝ)→ℝ
  | 0,_,_=>B
  | k+1,U,w=>
    let F' := cloneGroupBackward F k (fun j=>U (j+1)) (shiftSeq w)
    let B' := cloneGroupRead F B k (fun j=>U (j+1)) (shiftSeq w)
    cloneGroupReadStep U (w 0) F' B'

theorem clone_group_read_tame {F B : (V→ℝ)→ℝ} {C : ℝ}
    (hF : cloneVecControlled C F) (hB : Tame B)
    (l : ℕ) (U : ℕ→V→J→ℝ) (w : ℕ→ℝ) (hw : ∀ j,0≤w j) :
    Tame (cloneGroupRead F B l U w) := by
  induction l generalizing U w with
  | zero => exact hB
  | succ l ih =>
    obtain ⟨C',hF'⟩ := clone_group_backward_control hF l (fun j=>U (j+1)) (shiftSeq w) (fun j=>hw (j+1))
    exact clone_group_read_step_tame U (w 0) hF'
      (ih (fun j=>U (j+1)) (shiftSeq w) (fun j=>hw (j+1)))

/-- Simultaneous exact linear and exponential terminal-test
sandwich under each original normalized split transition.
No Taylor error is incurred as extra mesh levels are added. -/
theorem clone_group_read_sandwich {F G B H : (V→ℝ)→ℝ} {C D : ℝ}
    (hF : cloneVecControlled C F) (hG : cloneVecControlled D G)
    (hB : Tame B) (hH : Tame H)
    (hlo : ∀ x,B x≤G x-F x) (hhi : ∀ x,Real.exp (G x-F x)≤H x)
    (l : ℕ) (U : ℕ→V→J→ℝ) (w : ℕ→ℝ) (hw : ∀ j,w j∈Icc (0:ℝ) 1) (x : V→ℝ) :
    cloneGroupRead F B l U w x≤cloneGroupBackward G l U w x-cloneGroupBackward F l U w x ∧
    Real.exp (cloneGroupBackward G l U w x-cloneGroupBackward F l U w x)≤
      cloneGroupRead F H l U w x := by
  induction l generalizing U w x with
  | zero => exact ⟨hlo x,hhi x⟩
  | succ l ih =>
    let U' := fun j=>U (j+1)
    let w' := shiftSeq w
    let F' := cloneGroupBackward F l U' w'
    let G' := cloneGroupBackward G l U' w'
    let B' := cloneGroupRead F B l U' w'
    let H' := cloneGroupRead F H l U' w'
    have hw' (j : ℕ) : w' j∈Icc (0:ℝ) 1 := hw (j+1)
    obtain ⟨C',hF'⟩ := clone_group_backward_control hF l U' w' (fun j=>(hw' j).1)
    obtain ⟨D',hG'⟩ := clone_group_backward_control hG l U' w' (fun j=>(hw' j).1)
    have hB' : Tame B' := clone_group_read_tame hF hB l U' w' (fun j=>(hw' j).1)
    have hH' : Tame H' := clone_group_read_tame hF hH l U' w' (fun j=>(hw' j).1)
    have hh (u : V→ℝ) : B' u≤G' u-F' u ∧ Real.exp (G' u-F' u)≤H' u :=
      ih U' w' hw' u
    obtain ⟨R,hR⟩ := hH'.2
    obtain ⟨Q,hQ⟩ := hB'.2
    have hRd (u : V→ℝ) : G' u-F' u≤max 0 R :=
      (show G' u-F' u≤Real.exp (G' u-F' u) from by linarith only [Real.add_one_le_exp (G' u-F' u)]).trans ((hh u).2.trans (((le_abs_self _).trans (hR u)).trans (le_max_right _ _)))
    have hQd (u : V→ℝ) : -max 0 Q≤G' u-F' u := by
      have e := hQ u
      rw [abs_le] at e
      exact ((neg_le_neg (le_max_right (0:ℝ) Q)).trans e.1).trans (hh u).1
    have hg : Tame (fun u=>G' u-F' u) := by
      refine ⟨hG'.1.sub hF'.1,max (max 0 R) (max 0 Q),fun u=>abs_le.mpr ?_⟩
      exact ⟨(neg_le_neg (le_max_right _ _)).trans (hQd u),(hRd u).trans (le_max_left _ _)⟩
    let L := fun z=>x+cloneWindLinear U 0 z
    have hm : Measurable L := by
      apply measurable_pi_lambda
      intro v
      exact measurable_const.add (light_wind (U 0 v)).1
    have f := clone_group_linear_step_light U 0 hF' x
    have g := clone_group_linear_step_light U 0 hG' x
    let μ := (white J).tilted (fun z=>(w 0)*F' (L z))
    have : IsProbabilityMeasure μ := by
      dsimp only [μ,F',L]
      rw [← clone_logTilt_exact_actual f (w 0)]
      exact tilt_normal f (w 0)
    have e := clone_actual_log_draw_sandwich f g (pair_tame hg hm) (hw 0)
    have hlow := integral_mono (tame_int (pair_tame hB' hm) (μ:=μ))
      (tame_int (pair_tame hg hm) (μ:=μ)) (fun z=>(hh (L z)).1)
    have hhigh := integral_mono (tame_int (tame_exp (pair_tame hg hm)) (μ:=μ))
      (tame_int (pair_tame hH' hm) (μ:=μ)) (fun z=>(hh (L z)).2)
    exact ⟨hlow.trans e.1,e.2.trans hhigh⟩

end SK
end
end
#print axioms SK.clone_group_read_step_tame
#print axioms SK.clone_group_read_sandwich

/- END EXACT SOURCE SKCloneGroupPredictionRecursion.lean -/

/- BEGIN EXACT SOURCE SKCloneGroupPredictionKernel.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {J V P : Type} [Fintype J] [Fintype V] [MeasurableSpace P]

set_option linter.unusedSectionVars false in
private theorem clone_group_shift_meas (U : ℕ→V→J→ℝ) (x : V→ℝ) :
    Measurable (fun z=>x+cloneWindLinear U 0 z) := by
  apply measurable_pi_lambda
  intro v
  exact measurable_const.add (light_wind (U 0 v)).1

set_option linter.unusedSectionVars false in
theorem clone_group_joint_shift_meas (U : ℕ→V→J→ℝ) :
    Measurable (fun p : (V→ℝ)×(J→ℝ)=>p.1+cloneWindLinear U 0 p.2) := by
  apply measurable_pi_lambda
  intro v
  exact ((measurable_pi_apply v).comp measurable_fst).add
    ((light_wind (U 0 v)).1.comp measurable_snd)

/-- Genuine normalized one-step kernel on all coupled split bias
coordinates. Unused common/private coordinates may be zero. -/
def cloneGroupBiasKernel (U : ℕ→V→J→ℝ) (m : ℝ)
    {F : (V→ℝ)→ℝ} {C : ℝ} (hF : cloneVecControlled C F) :
    Kernel (V→ℝ) (V→ℝ) :=
  cloneParamTiltMap (white J) (fun p=>m*F (p.1+cloneWindLinear U 0 p.2))
    (fun p=>p.1+cloneWindLinear U 0 p.2)
    (measurable_const.mul (hF.1.comp (clone_group_joint_shift_meas U)))
    (clone_group_joint_shift_meas U)

instance clone_group_bias_kernel_markov (U : ℕ→V→J→ℝ) (m : ℝ)
    {F : (V→ℝ)→ℝ} {C : ℝ} (hF : cloneVecControlled C F) :
    IsMarkovKernel (cloneGroupBiasKernel U m hF) := by
  apply clone_param_tilt_map_markov
  intro x
  exact (clone_group_linear_step_light U 0 hF x).2 m

def cloneGroupBiasMarch {F : (V→ℝ)→ℝ} {C : ℝ} (hF : cloneVecControlled C F) :
    (l : ℕ)→(U : ℕ→V→J→ℝ)→(w : ℕ→ℝ)→(∀ j,0≤w j)→Kernel (V→ℝ) (V→ℝ)
  | 0,_,_,_=>Kernel.id
  | k+1,U,w,hw=>
    let U' := fun j=>U (j+1)
    let w' := shiftSeq w
    let h' : ∀ j,0≤w' j := fun j=>hw (j+1)
    let h := (clone_group_backward_control hF k U' w' h').choose_spec
    (cloneGroupBiasMarch hF k U' w' h') ∘ₖ (cloneGroupBiasKernel U (w 0) h)

instance clone_group_bias_march_markov {F : (V→ℝ)→ℝ} {C : ℝ}
    (hF : cloneVecControlled C F) (l : ℕ) (U : ℕ→V→J→ℝ) (w : ℕ→ℝ) (hw : ∀ j,0≤w j) :
    IsMarkovKernel (cloneGroupBiasMarch hF l U w hw) := by
  induction l generalizing U w with
  | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel (V→ℝ) (V→ℝ)))
  | succ l ih =>
    unfold cloneGroupBiasMarch
    dsimp only
    have := ih (fun j=>U (j+1)) (shiftSeq w) (fun j=>hw (j+1))
    exact inferInstance

theorem clone_group_read_march {F B : (V→ℝ)→ℝ} {C : ℝ} (hF : cloneVecControlled C F)
    (hB : Tame B) (l : ℕ) (U : ℕ→V→J→ℝ) (w : ℕ→ℝ) (hw : ∀ j,0≤w j) (x : V→ℝ) :
    cloneGroupRead F B l U w x=∫ y,B y ∂cloneGroupBiasMarch hF l U w hw x := by
  induction l generalizing U w x with
  | zero =>
    change B x=∫ y,B y ∂Kernel.id x
    rw [Kernel.id_apply,integral_dirac]
  | succ l ih =>
    let U' := fun j=>U (j+1)
    let w' := shiftSeq w
    let h' : ∀ j,0≤w' j := fun j=>hw (j+1)
    let hG := (clone_group_backward_control hF l U' w' h').choose_spec
    let η := cloneGroupBiasMarch hF l U' w' h'
    let κ := cloneGroupBiasKernel U (w 0) hG
    have : IsMarkovKernel η := inferInstanceAs (IsMarkovKernel (cloneGroupBiasMarch hF l U' w' h'))
    have : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel (cloneGroupBiasKernel U (w 0) hG))
    have := IsMarkovKernel.isProbabilityMeasure (κ:=(η ∘ₖ κ)) x
    have hInt : Integrable B ((η ∘ₖ κ) x) := tame_int hB
    change cloneGroupReadStep U (w 0) (cloneGroupBackward F l U' w')
      (cloneGroupRead F B l U' w') x = ∫ y,B y ∂(η ∘ₖ κ) x
    rw [Kernel.integral_comp hInt]
    have hB' := clone_group_read_tame hF hB l U' w' h'
    refine (integral_map (clone_group_shift_meas U x).aemeasurable hB'.1.aestronglyMeasurable).symm.trans ?_
    exact integral_congr_ae (ae_of_all _ (ih U' w' h'))

end SK
end
end
#print axioms SK.clone_group_read_march

/- END EXACT SOURCE SKCloneGroupPredictionKernel.lean -/

/- BEGIN EXACT SOURCE SKCloneActualGroupPrediction.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {I J : Type} [Fintype I] [Fintype J] {Γ β : ℝ}

def cloneGroupSpinKernel (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ) :
    Kernel (I→ℝ) (I→History 1) :=
  clonePiKernel (fun _ : I=>cloneOriginalTerminalKernel hΓ hβ X T)

instance clone_group_spin_kernel_markov (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (T : ℝ) :
    IsMarkovKernel (cloneGroupSpinKernel (I:=I) hΓ hβ X T) := by
  unfold cloneGroupSpinKernel
  infer_instance

/-- The exact original coupled terminal test propagated by the
normalized untested group bias law. The error remains θ²/2,
regardless of the number of mesh cells. -/
theorem clone_actual_group_read_bound (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern)
    (T θ : ℝ) {B : (I→History 1)→ℝ} (hB : Measurable B) (hCap : ∀ p,|B p|≤1)
    {C : ℝ} (hF : cloneVecControlled C (cloneActualTerminalLog Γ β X T 0 B))
    (l : ℕ) (U : ℕ→I→J→ℝ) (w : ℕ→ℝ) (hw : ∀ j,w j∈Icc (0:ℝ) 1) (x : I→ℝ) :
    let Fθ := cloneActualTerminalLog Γ β X T θ B
    let F := cloneActualTerminalLog Γ β X T 0 B
    let μ := ((cloneGroupSpinKernel hΓ hβ X T) ∘ₖ cloneGroupBiasMarch hF l U w
      (fun j=>(hw j).1)) x
    θ*(∫ p,B p ∂μ)≤cloneGroupBackward Fθ l U w x-cloneGroupBackward F l U w x ∧
    cloneGroupBackward Fθ l U w x-cloneGroupBackward F l U w x≤
      θ*(∫ p,B p ∂μ)+θ^2/2 := by
  intro Fθ F μ
  obtain ⟨hmθ,C',hC'⟩ := clone_actual_terminal_test_control hΓ hβ X T θ hB hCap
  have hΘ : cloneVecControlled C' Fθ := ⟨hmθ,hC'⟩
  let K := cloneGroupSpinKernel (I:=I) hΓ hβ X T
  let Z := fun y=>∫ p,θ*B p ∂K y
  let H := fun y=>∫ p,Real.exp (θ*B p) ∂K y
  have hB' : Tame B := ⟨hB,1,hCap⟩
  have hθ := tame_mul (tame_const θ) hB'
  have hE := tame_exp hθ
  have tameRead (A : (I→History 1)→ℝ) (hA : Tame A) : Tame (fun y=>∫ p,A p ∂K y) := by
    obtain ⟨D,hD⟩ := hA.2
    refine ⟨(hA.1.stronglyMeasurable.integral_kernel (κ:=K)).measurable, D,fun y=>?_⟩
    have := IsMarkovKernel.isProbabilityMeasure (κ:=K) y
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C:=D)
      (ae_of_all _ fun p=>by rw [Real.norm_eq_abs];exact hD p)).trans_eq (by simp)
  have hZ := tameRead _ hθ
  have hH := tameRead _ hE
  have eq (y : I→ℝ) : Real.exp (Fθ y-F y)=H y :=
    clone_actual_terminal_test_ratio hΓ hβ X T θ hB' y
  have hLow (y : I→ℝ) : Z y≤Fθ y-F y := by
    have := IsMarkovKernel.isProbabilityMeasure (κ:=K) y
    apply Real.exp_le_exp.mp
    exact (exp_center_le (tame_int hθ) (tame_int hE)).trans_eq (eq y).symm
  have H₁ := clone_group_read_sandwich hF hΘ hZ hH hLow (fun y=>(eq y).le) l U w hw x
  let η := cloneGroupBiasMarch hF l U w (fun j=>(hw j).1)
  have := IsMarkovKernel.isProbabilityMeasure (κ:=(K ∘ₖ η)) x
  have hZint : Integrable (fun p=>θ*B p) ((K ∘ₖ η) x) := tame_int hθ
  have hHint : Integrable (fun p=>Real.exp (θ*B p)) ((K ∘ₖ η) x) := tame_int hE
  have hZG : cloneGroupRead F Z l U w x=θ*(∫ p,B p ∂μ) := by
    rw [clone_group_read_march hF hZ l U w (fun j=>(hw j).1),← Kernel.integral_comp hZint]
    exact integral_const_mul θ B
  have hHG : cloneGroupRead F H l U w x=∫ p,Real.exp (θ*B p) ∂μ := by
    rw [clone_group_read_march hF hH l U w (fun j=>(hw j).1),← Kernel.integral_comp hHint]
  rw [hZG,hHG] at H₁
  have hU := clone_test_hoeffding (μ:=(K ∘ₖ η) x) hB.aemeasurable
    (ae_of_all _ fun p=>abs_le.mp (hCap p)) θ
  exact ⟨H₁.1,Real.exp_le_exp.mp (H₁.2.trans hU)⟩

end SK
end
end
#print axioms SK.clone_actual_group_read_bound

/- END EXACT SOURCE SKCloneActualGroupPrediction.lean -/

/- BEGIN EXACT SOURCE SKCloneGroupGaussianCrop.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} {f : A→B}

/-- Discarding unused independent Gaussian coordinates after a
tilt is exact whenever the physical score depends only on the
retained coordinates. The denominator also transports. -/
theorem clone_tilted_crop_map (hf : MeasurePreserving f μ ν) {F : B→ℝ} (hF : Measurable F) :
    (μ.tilted (fun x=>F (f x))).map f=ν.tilted F := by
  ext S hS
  rw [Measure.map_apply hf.measurable hS,tilted_apply' _ _ (hf.measurable hS),
    tilted_apply' _ _ hS]
  have eq : (∫ x,Real.exp (F (f x)) ∂μ) = ∫ x,Real.exp (F x) ∂ν :=
    sampled_integral hf hF.exp
  rw [eq,← lintegral_indicator (hf.measurable hS),← lintegral_indicator hS]
  let G := S.indicator (fun x=>ENNReal.ofReal (Real.exp (F x)/(∫ x,Real.exp (F x) ∂ν)))
  have hG : Measurable G := (hF.exp.div_const _).ennreal_ofReal.indicator hS
  have he : (fun x=>Set.indicator (f ⁻¹' S)
      (fun x=>ENNReal.ofReal (Real.exp (F (f x))/(∫ x,Real.exp (F x) ∂ν))) x) =
      fun x=>G (f x) := by
    funext x
    rfl
  rw [he]
  change (∫⁻ x,G (f x) ∂μ) = ∫⁻ x,G x ∂ν
  exact ((lintegral_map hG hf.measurable).symm :
    (∫⁻ x,G (f x) ∂μ) = ∫⁻ x,G x ∂μ.map f) |>.trans (by rw [hf.map_eq])

end SK
end
end
#print axioms SK.clone_tilted_crop_map

/- END EXACT SOURCE SKCloneGroupGaussianCrop.lean -/
