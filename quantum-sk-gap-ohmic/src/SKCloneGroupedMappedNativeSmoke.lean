module
public import SKCloneCutCellPredictorStable
public import SKCloneTerminalFullLaw
public import SKTBackward
public import SKCloneOriginalSplitFinitePredictor
public import SKCloneContinuumBridgeCoreSmoke
public import SKFTracks
public import SKClonePretopConditionalCoreSmoke
public import SKCloneConditionalIntegratedRead

/- BEGIN EXACT SOURCE SKCloneActualCutUniformNativeSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneTestedTerminalClock.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical
namespace SK

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M A : Ω→ℝ} {C β : ℝ}

theorem clone_terminal_action_tame (hM : Measurable M) (hA : Measurable A)
    (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A p|≤C) (s x : ℝ) :
    Tame (fun p : Ω=>x*M p+A p-s*(M p)^2/2) := by
  have hm : Tame M := ⟨hM,1,hCap⟩
  have ha : Tame A := ⟨hA,C,hA0⟩
  convert tame_add (tame_add (tame_mul (tame_const x) hm) ha)
    (tame_mul (tame_const (-s/2)) (tame_mul hm hm)) using 1
  funext p
  ring

/-- Retain any literal bounded signed terminal perturbation in
A. Its dependence on the actual scalar bias has slope at most
one, regardless of the strength of this terminal perturbation. -/
theorem clone_bounded_tested_terminal_control (hM : Measurable M) (hA : Measurable A)
    (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A p|≤C) (s : ℝ) :
    controlledLog |ScalarCascade.terminalValue μ M A s 0| (ScalarCascade.terminalValue μ M A s) ∧
      unitSlope (ScalarCascade.terminalValue μ M A s) := by
  have hD (x y : ℝ) :
      |ScalarCascade.terminalValue μ M A s x-ScalarCascade.terminalValue μ M A s y|≤|x-y| := by
    unfold ScalarCascade.terminalValue ScalarCascade.terminalMass
    apply log_expo_lip (μ:=μ) (clone_terminal_action_tame hM hA hCap hA0 s x)
      (clone_terminal_action_tame hM hA hCap hA0 s y)
    intro p
    rw [show x*M p+A p-s*(M p)^2/2-(y*M p+A p-s*(M p)^2/2)=(x-y)*M p by ring,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hCap p)
  refine ⟨⟨(ScalarCascade.clone_terminal_mass_meas hM hA s).log,fun x=>?_⟩,fun x y=>?_⟩
  · have e := hD x 0
    rw [sub_zero] at e
    calc
      _ = |(ScalarCascade.terminalValue μ M A s x-ScalarCascade.terminalValue μ M A s 0)+
          ScalarCascade.terminalValue μ M A s 0| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (add_le_add e le_rfl)
  · linarith only [(le_abs_self _).trans (hD x y)]

/-- The exact one-cell heat/counterterm identity is preserved
when any bounded terminal loop test is included in A. -/
theorem clone_bounded_tested_terminal_heat (hM : Measurable M) (hA : Measurable A)
    (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A p|≤C) {q T r : ℝ}
    (hVar : r^2=β^2*(T-q)) (hq : q≤T) :
    massStep 1 r (ScalarCascade.terminalValue μ M A (β^2*T)) =
      ScalarCascade.terminalValue μ M A (β^2*q) := by
  funext x
  let F := ScalarCascade.terminalValue μ M A (β^2*T)
  let Δ : ℝ≥0 := ⟨β^2*(T-q),mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hq)⟩
  have hF : controlledLog |F 0| F := (clone_bounded_tested_terminal_control hM hA hCap hA0 _).1
  change massStep 1 r F x=_
  have hm := step_mgf (d:=1) hF r x one_ne_zero
  simp only [one_mul] at hm
  rw [← Real.log_exp (massStep 1 r F x),hm]
  have law : MeasurePreserving (fun z : ℝ=> x+r*z) (gaussianReal 0 1) (gaussianReal x Δ) := by
    have h₁ := inc_law r
    have h₂ : incGaussian r=gaussianReal 0 Δ := by
      unfold incGaussian
      congr 1
      exact NNReal.eq hVar
    apply MeasurePreserving.comp (g:=fun z : ℝ=>x+z) _ h₁
    refine ⟨measurable_const.add measurable_id,?_⟩
    rw [h₂,gaussianReal_map_const_add,zero_add]
  rw [sampled_integral law hF.1.exp]
  have E := ScalarCascade.mass_one_terminal_value (μ:=μ) hM hA hCap hA0 (β^2*T) x Δ
  rw [show β^2*T-(Δ:ℝ)=β^2*q from by change β^2*T-β^2*(T-q)=_; ring] at E
  exact E

/-- Only the single grid cell crossing the physical cap can
alter the backward value: there is no accumulated late-tail
error and the arbitrary signed terminal perturbation is kept. -/
theorem clone_bounded_tested_terminal_cut_price (hM : Measurable M) (hA : Measurable A)
    (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A p|≤C)
    {q T r u : ℝ} (hq : q≤T) (hT : T≤1) (hr : r^2=β^2*(T-q)) (hu : u^2=β^2*(1-T))
    (w : ℕ→ℝ) (hw : inMass w) (l j : ℕ) (hm : w l∈Icc (0:ℝ) 1)
    (hTail : ∀ i∈Ico (l+1) (l+1+j),w i=1)
    (hV : u^2=(j:ℝ)*r^2)
    (x : ℝ) :
    |heatTower w (fun _=>r) (l+1+j) (ScalarCascade.terminalValue μ M A (β^2*1)) x -
        heatTower w (fun _=>r) l (ScalarCascade.terminalValue μ M A (β^2*q)) x|≤
      2*heatModulus r := by
  let F (q : ℝ) := ScalarCascade.terminalValue μ M A (β^2*q)
  have hF (a : ℝ) : controlledLog |F a 0| (F a) := (clone_bounded_tested_terminal_control hM hA hCap hA0 _).1
  have hSlope (a : ℝ) : unitSlope (F a) := (clone_bounded_tested_terminal_control hM hA hCap hA0 _).2
  have h₁ := block_combine (w:=w) (hF 1) zero_le_one (l+1) j hTail hV
  rw [clone_bounded_tested_terminal_heat (μ:=μ) hM hA hCap hA0 hu hT] at h₁
  change heatTower w (fun _=>r) (l+1+j) (F 1) =
    heatTower w (fun _=>r) l (massStep (w l) r (F T)) at h₁
  rw [h₁]
  have hB (y : ℝ) : |massStep (w l) r (F T) y-F q y|≤2*heatModulus r := by
    have e : massStep 1 r (F T)=F q :=
      clone_bounded_tested_terminal_heat (μ:=μ) hM hA hCap hA0 hr hq
    rw [← e]
    exact clone_scalar_single_cell_mass_error (hF T) (hSlope T) hm r y
  have hG := heat_step_bound (hF T) r hm.1
  rw [abs_le]
  have p := tower_le (E:=2*heatModulus r) hG (hF q) (fun i=>(hw i).1) (fun _=>le_rfl) (fun _=>r) l
    (fun y=>by linarith only [(abs_le.mp (hB y)).2]) x
  have m := tower_le (E:=2*heatModulus r) (hF q) hG (fun i=>(hw i).1) (fun _=>le_rfl) (fun _=>r) l
    (fun y=>by linarith only [(abs_le.mp (hB y)).1]) x
  constructor <;> linarith only [p,m]

end SK
end
end
#print axioms SK.clone_bounded_tested_terminal_control
#print axioms SK.clone_bounded_tested_terminal_heat
#print axioms SK.clone_bounded_tested_terminal_cut_price

/- END EXACT SOURCE SKCloneTestedTerminalClock.lean -/

/- BEGIN EXACT SOURCE SKCloneScalarTestedCutRead.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical
namespace SK

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M A B : Ω→ℝ} {C : ℝ}

private theorem clone_pull_translate {F B : ℝ→ℝ} {C : ℝ}
    (hF : controlledLog C F) (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (s x : ℝ) (l : ℕ) :
    pull s w l (fun y=>F (x+y)) (fun y=>B (x+y)) =
      fun y=>pull s w l F B (x+y) := by
  induction l generalizing C F B with
  | zero => rfl
  | succ l ih =>
    have h : transportCell (fun y=>F (x+y)) (w l) s (fun y=>B (x+y)) =
        fun y=>transportCell F (w l) s B (x+y) := by
      funext y
      unfold transportCell heatDraw
      simp only [add_assoc]
    change pull s w l (massStep (w l) s (fun y=>F (x+y)))
      (transportCell (fun y=>F (x+y)) (w l) s (fun y=>B (x+y))) = _
    rw [clone_mass_step_translate hF.1,h]
    exact ih (heat_step_bound hF s (hw l))

set_option linter.unusedTactic false in
/-- An arbitrary bounded terminal test is read under the
genuine normalized terminal spin law after the scalar path.
Its price derivative is controlled uniformly in the start. -/
theorem clone_scalar_actual_tested_sandwich (hM : Measurable M) (hA : Measurable A)
    (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A p|≤C)
    (hB : Measurable B) (hB0 : ∀ p,|B p|≤1) (t θ : ℝ)
    (w : ℕ→ℝ) (hw : inMass w) (r x : ℝ) (l : ℕ) :
    let F := ScalarCascade.terminalValue μ M A t
    let H := ScalarCascade.terminalValue μ M (fun p=>A p+θ*B p) t
    let K := ScalarCascade.cloneTerminalKernel μ M A t hM hA
    let J := pull r w l F (fun y=>∫ p,B p ∂K y) x
    let Δ := heatTower w (fun _=>r) l H x-heatTower w (fun _=>r) l F x
    θ*J≤Δ ∧ Δ≤θ*J+θ^2/2 := by
  intro F H K J Δ
  let A' := fun p=>A p+θ*B p
  have hA' : Measurable A' := hA.add (hB.const_mul θ)
  have hA'0 (p : Ω) : |A' p|≤C+|θ| := by
    unfold A'
    refine (abs_add_le ..).trans (add_le_add (hA0 p) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB0 p)
  have hF : controlledLog |F 0| F := (clone_bounded_tested_terminal_control hM hA hCap hA0 t).1
  have hH : controlledLog |H 0| H := (clone_bounded_tested_terminal_control hM hA' hCap hA'0 t).1
  have hlip (y : ℝ) : |H y-F y|≤|θ| := by
    unfold H F ScalarCascade.terminalValue ScalarCascade.terminalMass
    apply log_expo_lip (μ:=μ) (clone_terminal_action_tame hM hA' hCap hA'0 t y)
      (clone_terminal_action_tame hM hA hCap hA0 t y)
    intro p
    rw [show y*M p+(A p+θ*B p)-t*(M p)^2/2-(y*M p+A p-t*(M p)^2/2)=θ*B p by ring,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB0 p)
  have hK : IsMarkovKernel K := ScalarCascade.clone_terminal_kernel_markov hM hA hCap hA0 t
  have htest : Tame B := ⟨hB,1,hB0⟩
  have hW : Tame (fun p=>θ*B p) := tame_mul (tame_const θ) htest
  have hE : Tame (fun p=>Real.exp (θ*B p)) := tame_exp hW
  have eq (y : ℝ) : Real.exp (H y-F y)=∫ p,Real.exp (θ*B p) ∂K y := by
    have fi := ScalarCascade.terminal_positive (μ:=μ) hM hA hCap hA0 t y
    have gi := ScalarCascade.terminal_positive (μ:=μ) hM hA' hCap hA'0 t y
    change Real.exp (_-_) = ∫ p,Real.exp (θ*B p) ∂μ.tilted (ScalarCascade.cloneTerminalAction M A t y)
    rw [integral_exp_tilted,Real.exp_sub]
    unfold H F ScalarCascade.terminalValue
    rw [Real.exp_log gi,Real.exp_log fi]
    change ScalarCascade.terminalMass μ M A' t y / _ = _ / _
    congr 1
    unfold ScalarCascade.terminalMass ScalarCascade.cloneTerminalAction A'
    congr 1
    funext p
    congr 1
    simp only [Pi.add_apply]
    ring
  have hSpan (G : ℝ→ℝ) (D : ℝ) (hG : controlledLog D G) :
      controlledLog (D+|x|) (fun y=>G (x+y)) := by
    refine ⟨hG.1.comp (measurable_const.add measurable_id),fun y=>?_⟩
    linarith only [hG.2 (x+y),abs_add_le x y]
  let S := march w r l (fun y=>F (x+y))
  have hS : IsProbabilityMeasure S := march_prob (hSpan F _ hF) (fun i=>(hw i).1) r l
  let L : Kernel ℝ Ω := K ∘ₖ Kernel.deterministic (fun y : ℝ=>x+y)
    (measurable_const.add measurable_id)
  have hL : IsMarkovKernel L := inferInstance
  let η := Kernel.const Unit S
  have : IsMarkovKernel η := inferInstance
  let ν := (L ∘ₖ η) ()
  have : IsProbabilityMeasure ν := IsMarkovKernel.isProbabilityMeasure (κ:=L ∘ₖ η) ()
  have lval (y : ℝ) : L y=K (x+y) := by
    rw [show L = K ∘ₖ Kernel.deterministic (fun y : ℝ=>x+y)
      (measurable_const.add measurable_id) from rfl,Kernel.comp_deterministic_eq_comap]
    rfl
  have read (G : Ω→ℝ) (hG : Tame G) :
      (∫ p,G p ∂ν) = ∫ y,(∫ p,G p ∂K (x+y)) ∂S := by
    rw [show ν=(L ∘ₖ η) () from rfl,Kernel.integral_comp (tame_int hG)]
    simp only [η,Kernel.const_apply,lval]
  have hJ : (∫ p,B p ∂ν)=J := by
    rw [read B htest]
    have hG (y : ℝ) : |∫ p,B p ∂K y|≤1 := by
      have := hK.isProbabilityMeasure y
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (C:=1)
        (ae_of_all _ (fun p=>by rw [Real.norm_eq_abs]; exact hB0 p))).trans_eq (by simp)
    have hGt : Tame (fun y=>∫ p,B p ∂K (x+y)) :=
      ⟨(hB.stronglyMeasurable.integral_kernel (κ:=K)).measurable.comp
        (measurable_const.add measurable_id),1,fun y=>hG (x+y)⟩
    let T := fun y=>∫ p,B p ∂K y
    change (∫ y,T (x+y) ∂S)=J
    rw [show S=march w r l (fun y=>F (x+y)) from rfl,
      march_pull (hSpan F _ hF) (fun i=>(hw i).1) r l hGt,
      clone_pull_translate (B:=T) hF w (fun i=>(hw i).1) r x l]
    change pull r w l F T (x+0)=J
    rw [add_zero]
  have s := march_sandwich (hSpan F _ hF) (hSpan H _ hH)
    (show Tame (fun y=>H (x+y)-F (x+y)) from
      ⟨(hH.1.sub hF.1).comp (measurable_const.add measurable_id),|θ|,fun y=>hlip _⟩) hw r l
  rw [clone_heat_tower_translate hH w _ (fun i=>(hw i).1),
    clone_heat_tower_translate hF w _ (fun i=>(hw i).1)] at s
  simp only [add_zero] at s
  change (∫ y,H (x+y)-F (x+y) ∂S)≤Δ ∧ Real.exp Δ≤
    ∫ y,Real.exp (H (x+y)-F (x+y)) ∂S at s
  have upper : Real.exp Δ≤∫ p,Real.exp (θ*B p) ∂ν := by
    rw [read _ hE]
    exact s.2.trans_eq (integral_congr_ae (ae_of_all _ (fun y=>eq _)))
  have lo (y : ℝ) : (∫ p,θ*B p ∂K (x+y))≤H (x+y)-F (x+y) := by
    have := hK.isProbabilityMeasure (x+y)
    exact Real.exp_le_exp.mp ((exp_center_le (tame_int hW) (tame_int hE)).trans_eq (eq _).symm)
  have hh := clone_test_hoeffding (μ:=ν) hB.aemeasurable (ae_of_all _ (fun p=>abs_le.mp (hB0 p))) θ
  rw [hJ] at hh
  refine ⟨?_,Real.exp_le_exp.mp (upper.trans hh)⟩
  rw [← hJ,← integral_const_mul,read _ hW]
  have hMeas := (hW.1.stronglyMeasurable.integral_kernel (κ:=K)).measurable
  refine (integral_mono (tame_int ⟨hMeas.comp (measurable_const.add measurable_id),|θ|,fun y=>?_⟩)
    (tame_int ⟨(hH.1.sub hF.1).comp (measurable_const.add measurable_id),|θ|,fun y=>hlip _⟩)
    lo).trans s.1
  have := hK.isProbabilityMeasure (x+y)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=|θ|) (ae_of_all _ (fun p=>?_))).trans_eq (by simp)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hB0 p)

/-- Every signed bounded spin read survives the original cut
against the virtual full Pass12 path: this is uniform in the
starting bias and contains no per-cell accumulation. -/
theorem clone_scalar_actual_cut_read_error (hM : Measurable M) (hA : Measurable A)
    (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A p|≤C)
    (hB : Measurable B) (hB0 : ∀ p,|B p|≤1)
    {β q T r u θ : ℝ} (hθ : 0<θ) (hq : q≤T) (hT : T≤1)
    (hr : r^2=β^2*(T-q)) (hu : u^2=β^2*(1-T))
    (w : ℕ→ℝ) (hw : inMass w) (l j : ℕ)
    (hTail : ∀ i∈Ico (l+1) (l+1+j),w i=1)
    (hV : u^2=(j:ℝ)*r^2) (x : ℝ) :
    let F := fun t=>ScalarCascade.terminalValue μ M A (β^2*t)
    let K := fun t=>ScalarCascade.cloneTerminalKernel μ M A (β^2*t) hM hA
    |pull r w (l+1+j) (F 1) (fun y=>∫ p,B p ∂K 1 y) x -
      pull r w l (F q) (fun y=>∫ p,B p ∂K q y) x|≤
      (4*heatModulus r+θ^2/2)/θ := by
  intro F K
  let A' := fun p=>A p+θ*B p
  let Ft := fun t=>ScalarCascade.terminalValue μ M A' (β^2*t)
  have hA' : Measurable A' := hA.add (hB.const_mul θ)
  have hA'0 (p : Ω) : |A' p|≤C+|θ| := by
    unfold A'
    refine (abs_add_le ..).trans (add_le_add (hA0 p) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB0 p)
  let U := fun t i=>pull r w i (F t) (fun y=>∫ p,B p ∂K t y) x
  let P := fun t i=>heatTower w (fun _=>r) i (F t) x
  let P' := fun t i=>heatTower w (fun _=>r) i (Ft t) x
  have hl := clone_scalar_actual_tested_sandwich (μ:=μ) hM hA hCap hA0 hB hB0 (β^2*1) θ
    w hw r x (l+1+j)
  have ht := clone_scalar_actual_tested_sandwich (μ:=μ) hM hA hCap hA0 hB hB0 (β^2*q) θ
    w hw r x l
  change θ*U 1 (l+1+j)≤P' 1 (l+1+j)-P 1 (l+1+j) ∧
    P' 1 (l+1+j)-P 1 (l+1+j)≤θ*U 1 (l+1+j)+θ^2/2 at hl
  change θ*U q l≤P' q l-P q l ∧ P' q l-P q l≤θ*U q l+θ^2/2 at ht
  have e := clone_bounded_tested_terminal_cut_price (μ:=μ) hM hA hCap hA0 hq hT hr hu
    w hw l j (hw l) hTail hV x
  have et := clone_bounded_tested_terminal_cut_price (μ:=μ) hM hA' hCap hA'0 hq hT hr hu
    w hw l j (hw l) hTail hV x
  change |P 1 (l+1+j)-P q l|≤2*heatModulus r at e
  change |P' 1 (l+1+j)-P' q l|≤2*heatModulus r at et
  change |U 1 (l+1+j)-U q l|≤(4*heatModulus r+θ^2/2)/θ
  rw [abs_le]
  refine ⟨?_,(le_div_iff₀ hθ).mpr ?_⟩
  · rw [neg_le,neg_sub]
    apply (le_div_iff₀ hθ).mpr
    linarith only [hl.2,ht.1,(abs_le.mp e).2,(abs_le.mp et).1]
  · linarith only [hl.1,ht.2,(abs_le.mp e).1,(abs_le.mp et).2]

end SK
end
end
#print axioms SK.clone_scalar_actual_tested_sandwich
#print axioms SK.clone_scalar_actual_cut_read_error

/- END EXACT SOURCE SKCloneScalarTestedCutRead.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalUniformClock.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

def cloneOriginalUniformCut (k b : ℕ) (T : ℝ) (j : ℕ) : ℝ :=
  if j≤b then level k j else T

def cloneOriginalUniformCutMass (α : Measure ↥Band) (k b : ℕ) (j : ℕ) : ℝ :=
  if j<b then slabMass α k j else 1

theorem clone_original_uniform_cut_clock (k b a : ℕ) (T : ℝ) (ha : a≤b) (hT : level k b≤T) :
    let t := cloneOriginalUniformCut k b T
    t 0=0 ∧ t a=level k a ∧ t (b+1)=T ∧ t (b+2)=T ∧ Monotone t := by
  dsimp only
  refine ⟨?_,by simp [cloneOriginalUniformCut,ha],by simp [cloneOriginalUniformCut],
    by simp [cloneOriginalUniformCut,show ¬b+2≤b by omega],?_⟩
  · simp [cloneOriginalUniformCut,level]
  · intro i j h
    by_cases hj : j≤b
    · simpa only [cloneOriginalUniformCut,hj,h.trans hj,if_true] using level_mono k h
    · simp only [cloneOriginalUniformCut,hj,if_false]
      split_ifs
      · exact (level_mono k ‹i≤b›).trans hT
      · exact le_rfl

theorem clone_original_uniform_cut_mass {α : Measure ↥Band} [IsProbabilityMeasure α] (k b : ℕ) :
    (∀ j,cloneOriginalUniformCutMass α k b j∈Icc (0:ℝ) 1) ∧
      Monotone (cloneOriginalUniformCutMass α k b) := by
  have h (j : ℕ) : cloneOriginalUniformCutMass α k b j∈Icc (0:ℝ) 1 := by
    by_cases hj : j<b
    · simpa only [cloneOriginalUniformCutMass,hj,if_true] using slab_unit (α:=α) k j
    · simp [cloneOriginalUniformCutMass,hj]
  refine ⟨h,?_⟩
  intro i j hij
  by_cases hj : j<b
  · simpa only [cloneOriginalUniformCutMass,hj,hij.trans_lt hj,if_true] using
      monotone_nat_of_le_succ (slab_order (α:=α) k) hij
  · simpa only [cloneOriginalUniformCutMass,hj,if_false] using (h i).2

theorem clone_original_uniform_cut_width {β T : ℝ} (hβ : 0<β)
    (k b : ℕ) :
    let t := cloneOriginalUniformCut k b T
    (∀ j<b,cloneOriginalScalarWidth β t j=width β k) ∧
      cloneOriginalScalarWidth β t b=cutSigma β (level k b) T := by
  intro t
  constructor
  · intro j hj
    change Real.sqrt (β^2*((if j+1≤b then level k (j+1) else T)-
      (if j≤b then level k j else T)))=width β k
    rw [if_pos (by omega),if_pos hj.le]
    have h : level k (j+1)-level k j=1/((k:ℝ)+1) := by
      unfold level
      push_cast
      ring
    rw [h]
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by unfold width; positivity)).mp
    rw [Real.sq_sqrt (by positivity),width,div_pow,Real.sq_sqrt (by positivity)]
    ring
  · unfold cloneOriginalScalarWidth cutSigma t cloneOriginalUniformCut
    rw [if_neg (by omega),if_pos le_rfl]

/-- Exact cost of the actual physically admissible uniform cut:
the last two steps telescope the physical T² without changing
the scalar clock's left-side masses. -/
theorem clone_original_uniform_cut_exact_cost {α : Measure ↥Band} [IsProbabilityMeasure α]
    {β T : ℝ} (d k b a : ℕ) (hd : 0<d) (ha : a≤b) (P ρ : Kern) (hP : ‖P‖=1)
    (hT : level k b≤T) (hρ : T≤‖ρ‖) :
    let t := cloneOriginalUniformCut k b T
    let w := clonePhysicalGroupWeight d (b+1) (level k a) t (cloneOriginalUniformCutMass α k b)
    (∑ j∈Finset.range (b+2),w j*
      (cloneCompensatorSlope d (b+1) β (level k a) P ρ t j)^2/2)=
      (d:ℝ)*(β^2/4)*((∑ j∈Finset.range b,slabMass α k j*squareStep k j)+
        ‖ρ‖^2-level k b^2) := by
  intro t w
  have h := clone_original_uniform_cut_clock k b a T ha hT
  have ht : t a=level k a := h.2.1
  have hS : 0≤level k a := by unfold level; positivity
  have hST : level k a≤t (b+1) := ht.symm.le.trans (h.2.2.2.2 (by omega : a≤b+1))
  have hTb : t (b+1)=T := h.2.2.1
  have hR : t (b+1)≤‖ρ‖ := hTb.le.trans hρ
  have split (j : ℕ) (hj : j<b+1) : t (j+1)≤level k a ∨ level k a≤t j := by
    by_cases hj' : j<a
    · exact Or.inl ((h.2.2.2.2 (by omega : j+1≤a)).trans_eq ht)
    · exact Or.inr (ht.symm.le.trans (h.2.2.2.2 (le_of_not_gt hj')))
  rw [clone_physical_group_cost_exact d (b+1) hd P ρ hP t
    (cloneOriginalUniformCutMass α k b) h.1 hS hST hR h.2.2.2.2 split]
  rw [Finset.sum_range_succ]
  · have round : (∑ j∈Finset.range b,(d:ℝ)*β^2*cloneOriginalUniformCutMass α k b j*
      (t (j+1)^2-t j^2)/4) =
        (d:ℝ)*(β^2/4)*(∑ j∈Finset.range b,slabMass α k j*squareStep k j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have h' := Finset.mem_range.mp hj
      simp only [cloneOriginalUniformCutMass,h',if_true,t,cloneOriginalUniformCut,
        show j+1≤b by omega,h'.le,squareStep]
      ring
    rw [round,hTb]
    simp only [cloneOriginalUniformCutMass,lt_irrefl,if_false,t,cloneOriginalUniformCut,le_refl,if_true]
    ring

end SK
end
end
#print axioms SK.clone_original_uniform_cut_clock
#print axioms SK.clone_original_uniform_cut_mass
#print axioms SK.clone_original_uniform_cut_width
#print axioms SK.clone_original_uniform_cut_exact_cost

/- END EXACT SOURCE SKCloneOriginalUniformClock.lean -/

/- END EXACT SOURCE SKCloneActualCutUniformNativeSmoke.lean -/

/- BEGIN EXACT SOURCE SKCloneActualConditionalLimit.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M A B : Ω→ℝ} {C β s : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- Exact scalar Pass12 arbitrary-start read, with the actual
physical terminal spin law at the top of the unit extension. -/
def cloneActualFullSuffixRead (β : ℝ) (α : Measure ↥Band) (F G : ℝ→ℝ)
    (t : ℝ) (k : ℕ) : ℝ→ℝ :=
  pull (width (flowScale β t) k) (slabMass (rescaledLaw t α) k) (k+1) F G

/-- At a fixed original split, every bounded measurable tested
spin expectation converges uniformly in the real initial bias.
Keeping the perturbation inside the actual Boltzmann weight
preserves the unit-slope cutoff and avoids any smooth-test premise. -/
theorem clone_actual_tested_suffix_uniform_limit (hM : Measurable M) (hA : Measurable A)
    (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A p|≤C)
    (hB : Measurable B) (hB0 : ∀ p,|B p|≤1) (u : ℝ)
    {t : ℕ→ℝ} {k : ℕ→ℕ} (ht : Tendsto t atTop (𝓝 s)) (hk : Tendsto k atTop atTop) :
    let F := ScalarCascade.terminalValue μ M A u
    let G := fun x=>∫ p,B p ∂ScalarCascade.cloneTerminalKernel μ M A u hM hA x
    ∃ P : ℝ→ℝ,Continuous P ∧
      TendstoUniformly (fun n=>cloneActualFullSuffixRead β α F G (t n) (k n)) P atTop := by
  intro F G
  let Ft (θ : ℝ) := ScalarCascade.terminalValue μ M (fun p=>A p+θ*B p) u
  let g := fun n=>cloneActualFullSuffixRead β α F G (t n) (k n)
  let Q (θ : ℝ) (n : ℕ) (x : ℝ) :=
    (cloneRescaledSuffixGrid β α (Ft θ) (t n) (k n) x-
      cloneRescaledSuffixGrid β α F (t n) (k n) x)/θ
  let V (θ : ℝ) (x : ℝ) := (movingValue β α (Ft θ) s x-movingValue β α F s x)/θ
  have hF := clone_bounded_tested_terminal_control (μ:=μ) hM hA hCap hA0 u
  have hT (θ : ℝ) : controlledLog |Ft θ 0| (Ft θ) ∧ unitSlope (Ft θ) := by
    refine clone_bounded_tested_terminal_control (μ:=μ) hM (hA.add (hB.const_mul θ)) hCap
      (C:=C+|θ|) (fun p=>?_ ) u
    refine (abs_add_le ..).trans (add_le_add (hA0 p) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hB0 p)
  refine clone_uniform_prediction_continuous g Q V (fun θ hθ=>?_ ) (fun θ _=>?_ )
    (fun θ hθ n x=>?_ )
  · have hU₀ := clone_uniform_rescaled_suffix_grid (β:=β) (α:=α) hF.1 hF.2 ht hk
    have hU₁ := clone_uniform_rescaled_suffix_grid (β:=β) (α:=α) (hT θ).1 (hT θ).2 ht hk
    rw [Metric.tendstoUniformly_iff] at hU₀ hU₁ ⊢
    intro ε hε
    have he : 0<ε*θ/2 := by positivity
    filter_upwards [hU₀ _ he,hU₁ _ he] with n h₀ h₁ x
    have E₀ := h₀ x
    have E₁ := h₁ x
    rw [Real.dist_eq,abs_lt] at E₀ E₁
    change |V θ x-Q θ n x|<ε
    unfold V Q
    rw [← sub_div,abs_div,abs_of_pos hθ,div_lt_iff₀ hθ,abs_lt]
    constructor <;> linarith only [E₀.1,E₀.2,E₁.1,E₁.2]
  · exact ((clone_suffix_limit_continuous (β:=β) (α:=α) (hT θ).1 (hT θ).2 s).sub
      (clone_suffix_limit_continuous (β:=β) (α:=α) hF.1 hF.2 s)).div_const θ
  · let w := slabMass (rescaledLaw (t n) α) (k n)
    let r := width (flowScale β (t n)) (k n)
    have e := clone_scalar_actual_tested_sandwich (μ:=μ) hM hA hCap hA0 hB hB0 u θ
      w (fun i=>slab_unit (α:=rescaledLaw (t n) α) (k n) i) r x (k n+1)
    have eq : treeSite (flowScale β (t n)) (k n) = (fun _=>r) := rfl
    have hQ : Q θ n x=(heatTower w (fun _=>r) (k n+1) (Ft θ) x-
      heatTower w (fun _=>r) (k n+1) F x)/θ := by unfold Q cloneRescaledSuffixGrid w; rw [eq]
    have hG : g n x=pull r w (k n+1) F G x := rfl
    rw [hQ,hG]
    change θ*pull r w (k n+1) F G x≤_ ∧ _≤θ*pull r w (k n+1) F G x+θ^2/2 at e
    exact ⟨(le_div_iff₀ hθ).mpr (by linarith only [e.1]),
      (div_le_iff₀ hθ).mpr (by nlinarith only [e.2])⟩

end SK
end
end
#print axioms SK.clone_actual_tested_suffix_uniform_limit

/- END EXACT SOURCE SKCloneActualConditionalLimit.lean -/

/- BEGIN EXACT SOURCE SKCloneGroupedActualProductLimit.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {A : Type*} {I : Type*} {F : I→ℕ→A→ℝ} {G : I→A→ℝ}

private theorem clone_unit_product_difference (S : Finset I) (f g : I→ℝ)
    (hf : ∀ i∈S,|f i|≤1) (hg : ∀ i∈S,|g i|≤1) :
    |(∏ i∈S,f i)-(∏ i∈S,g i)|≤∑ i∈S,|f i-g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hSf (i : I) (hi : i∈S) := hf i (Finset.mem_insert_of_mem hi)
    have hSg (i : I) (hi : i∈S) := hg i (Finset.mem_insert_of_mem hi)
    have hF : |∏ i∈S,f i|≤1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) hSf
    rw [Finset.prod_insert hj,Finset.prod_insert hj,Finset.sum_insert hj,
      show f j*(∏ i∈S,f i)-g j*(∏ i∈S,g i)=
        (f j-g j)*(∏ i∈S,f i)+g j*((∏ i∈S,f i)-(∏ i∈S,g i)) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hF)
      ((mul_le_of_le_one_left (abs_nonneg _) (hg j (Finset.mem_insert_self ..))).trans (ih hSf hSg))

theorem clone_unit_group_products_uniform [Fintype I] (hf : ∀ i n x,|F i n x|≤1)
    (hg : ∀ i x,|G i x|≤1) (h : ∀ i,TendstoUniformly (F i) (G i) atTop) :
    TendstoUniformly (fun n x=>∏ i,F i n x) (fun x=>∏ i,G i x) atTop := by
  classical
  refine Metric.tendstoUniformly_iff.mpr (fun ε hε=>?_ )
  let m : ℝ := (Fintype.card I:ℝ)+1
  have hm : 0<m := by unfold m; positivity
  have ee : 0<ε/m := div_pos hε hm
  have hev : ∀ᶠ n in atTop,∀ i x,dist (G i x) (F i n x)<ε/m := by
    rw [Filter.eventually_all]
    exact fun i=>Metric.tendstoUniformly_iff.mp (h i) _ ee
  filter_upwards [hev] with n hn x
  rw [Real.dist_eq]
  have e := clone_unit_product_difference (Finset.univ : Finset I) (fun i=>G i x) (fun i=>F i n x)
    (fun i _=>hg i x) (fun i _=>hf i n x)
  refine e.trans_lt ?_
  calc
    _ ≤ ∑ i:I, ε/m := Finset.sum_le_sum fun i _=>by
      have hi := hn i x
      rw [Real.dist_eq] at hi
      exact hi.le
    _ = (Fintype.card I:ℝ)*(ε/m) := by simp [nsmul_eq_mul]
    _ < ε := by
      rw [← mul_div_assoc,div_lt_iff₀ hm]
      unfold m
      nlinarith only [hε]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M A₀ : Ω→ℝ} {C β s : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]

/-- Finite mixed product tests of the original terminal paths
have the explicit same-start continuum expectation and converge
after integrating against the actual (moving) split marginal.
No independence claim is made before the one shared prefix. -/
theorem clone_actual_grouped_full_product_limit [Fintype I]
    (hM : Measurable M) (hA : Measurable A₀) (hCap : ∀ p,|M p|≤1) (hA0 : ∀ p,|A₀ p|≤C)
    (B : I→Ω→ℝ) (hB : ∀ i,Measurable (B i)) (hB0 : ∀ i p,|B i p|≤1) (u : ℝ)
    {t : ℕ→ℝ} {k : ℕ→ℕ} (ht : Tendsto t atTop (𝓝 s)) (hk : Tendsto k atTop atTop)
    {η : ℕ→ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ} (hη : Tendsto η atTop (𝓝 ρ)) :
    let F := ScalarCascade.terminalValue μ M A₀ u
    let G := fun i x=>∫ p,B i p ∂ScalarCascade.cloneTerminalKernel μ M A₀ u hM hA x
    let S := fun i n=>cloneActualFullSuffixRead β α F (G i) (t n) (k n)
    ∃ P : I→ℝ→ℝ, (∀ i,Continuous (P i)) ∧ (∀ i x,|P i x|≤1) ∧
      (∀ i,TendstoUniformly (S i) (P i) atTop) ∧
      Tendsto (fun n=>∫ y,∏ i,S i n y ∂(η n).toMeasure) atTop
        (𝓝 (∫ y,∏ i,P i y ∂ρ.toMeasure)) := by
  intro F G S
  have hS (i : I) := clone_actual_tested_suffix_uniform_limit (μ:=μ) (α:=α) (β:=β)
    hM hA hCap hA0 (hB i) (hB0 i) u ht hk
  change ∀ i,∃ P : ℝ→ℝ,Continuous P ∧ TendstoUniformly (S i) P atTop at hS
  choose P hc hP using hS
  let K := ScalarCascade.cloneTerminalKernel μ M A₀ u hM hA
  have hK : IsMarkovKernel K := ScalarCascade.clone_terminal_kernel_markov hM hA hCap hA0 u
  have hg (i : I) (y : ℝ) : |G i y|≤1 := by
    have := hK.isProbabilityMeasure y
    change |∫ p,B i p ∂K y|≤1
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C:=1)
      (ae_of_all _ (fun p=>by rw [Real.norm_eq_abs]; exact hB0 i p))).trans_eq (by simp)
  have hgT (i : I) : Tame (G i) :=
    ⟨((hB i).stronglyMeasurable.integral_kernel (κ:=K)).measurable,1,hg i⟩
  have f : controlledLog |F 0| F := (clone_bounded_tested_terminal_control (μ:=μ) hM hA hCap hA0 u).1
  have hSc (i : I) (n : ℕ) (x : ℝ) : |S i n x|≤1 :=
    clone_scalar_pull_unit_bound f (hgT i) (hg i) _ (fun j=>measureReal_nonneg) _ _ x
  have hPc (i : I) (x : ℝ) : |P i x|≤1 :=
    le_of_tendsto ((hP i).tendsto_at x).abs (Eventually.of_forall fun n=>hSc i n x)
  have hpMeas (n : ℕ) : Measurable (fun y=>∏ i,S i n y) :=
    Finset.measurable_fun_prod _ (fun i _=>
      (clone_scalar_pull_tame f (hgT i) _ (fun j=>measureReal_nonneg) _ _).1)
  have hpC : Continuous (fun y=>∏ i,P i y) :=
    continuous_finsetProd _ (fun i _=>hc i)
  have prodCap (H : I→ℝ) (c : ∀ i,|H i|≤1) : |∏ i,H i|≤1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>c i)
  exact ⟨P,hc,hPc,hP,clone_integrate_uniform_prediction hpMeas
    (fun n y=>prodCap _ fun i=>hSc i n y) hpC (fun y=>prodCap _ fun i=>hPc i y)
    (clone_unit_group_products_uniform hSc hPc hP) hη⟩

end SK
end
end
#print axioms SK.clone_unit_group_products_uniform
#print axioms SK.clone_actual_grouped_full_product_limit

/- END EXACT SOURCE SKCloneGroupedActualProductLimit.lean -/

/- BEGIN EXACT SOURCE SKCloneOriginalShortPhysicalCell.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

/-- Exactly remove the last (possibly zero-width) physically
present independent scalar cell. This also transports an arbitrary
bounded mixed spin test, not only a pure product test. -/
theorem clone_original_short_private_cell {Γ β q T : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (hQt : q≤T) (d : ℕ) {B : (Fin d→History 1)→ℝ} (hB : Tame B) :
    let F := fun t=>cloneActualTerminalLog Γ β X t 0 B
    let K := fun t=>cloneGroupSpinKernel (I:=Fin d) hΓ hβ X t
    let Z := fun t y=>∫ p,B p ∂K t y
    let U := clonePhysicalStaticDriver (d:=d) 0 (fun _=>cutSigma β q T)
    cloneGroupBackward (F T) 1 U (fun _=>1)=F q ∧
      cloneGroupRead (F T) (Z T) 1 U (fun _=>1)=Z q := by
  intro F K Z U
  let H := printedScalarTerminal Γ β X T
  have hH : controlledLog |H 0| H := by
    refine ⟨(continuous_iff_continuousAt.mpr fun y=>
      (scalar_terminal_actual_mean hΓ hβ X T y).continuousAt).measurable,fun y=>?_⟩
    rw [add_comm]
    exact terminal_linear hΓ hβ X T y
  have sq : (cutSigma β q T)^2=β^2*(T-q) :=
    Real.sq_sqrt (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hQt))
  have hHeat : massStep 1 (cutSigma β q T) H = printedScalarTerminal Γ β X q := by
    funext y
    have e := spin_heat hΓ hβ X q T y (cutSigma β q T) sq
    simpa only [printed_terminal_eq] using e
  have ef (t : ℝ) : F t = fun y=>∑ i,printedScalarTerminal Γ β X t (y i) :=
    funext (clone_actual_terminal_log_zero hΓ hβ X t B)
  have gH : cloneVecControlled ((d:ℝ)*|H 0|) (F T) := by
    rw [ef]
    exact clone_separable_vector_control hH
  constructor
  · funext y
    change cloneGroupLogStep U 1 (F T) y=F q y
    rw [ef T,ef q,clone_zero_test_private_step hH]
    simp only [hHeat]
  · funext y
    change cloneGroupReadStep U 1 (F T) (Z T) y=Z q y
    have hZ : Measurable (Z T) := (hB.1.stronglyMeasurable.integral_kernel (κ:=K T)).measurable
    rw [clone_group_read_step_integral U 1 gH hZ y]
    let L := cloneScalarGaussianStep H hH.1 1 (cutSigma β q T)
    let hL : IsMarkovKernel L := clone_scalar_gaussian_step_markov hH.1
      (fun x=>(hH.2 x).trans_eq (add_comm _ _)) 1 (cutSigma β q T)
    let := hL
    have hBias : cloneGroupBiasKernel U 1 gH y=(clonePiKernel (fun _ : Fin d=>L)) y := by
      let gH' := clone_separable_vector_control (d:=d) hH
      have eq : cloneGroupBiasKernel U 1 gH y=cloneGroupBiasKernel U 1 gH' y := by
        change (((white (Unit⊕Fin d)).tilted (fun z=>1*F T (y+cloneWindLinear U 0 z))).map
          (fun z=>y+cloneWindLinear U 0 z)) =
          (((white (Unit⊕Fin d)).tilted (fun z=>1*∑ i,H ((y+cloneWindLinear U 0 z) i))).map
          (fun z=>y+cloneWindLinear U 0 z))
        rw [ef T]
      rw [eq]
      exact clone_physical_group_private_bias_update (fun _=>cutSigma β q T) 1 hH.1
        (fun y=>(hH.2 y).trans_eq (add_comm _ _)) gH' y
    rw [hBias]
    have hInt : Integrable B ((K T ∘ₖ clonePiKernel (fun _ : Fin d=>L)) y) := tame_int hB
    change (∫ z,(∫ p,B p ∂K T z) ∂clonePiKernel (fun _ : Fin d=>L) y)=_
    rw [← Kernel.integral_comp hInt]
    have e : K T ∘ₖ clonePiKernel (fun _ : Fin d=>L) = K q :=
      clone_original_unit_cut_product hΓ hβ X hQt d hH
    rw [e]

end SK
end
end
#print axioms SK.clone_original_short_private_cell

/- END EXACT SOURCE SKCloneOriginalShortPhysicalCell.lean -/
