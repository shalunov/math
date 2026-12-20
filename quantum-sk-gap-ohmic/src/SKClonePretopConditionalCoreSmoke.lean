module
public import SKCloneConditionalSuffixGrid
public import SKTHeatLaw
public import SKFEntropy
public import SKClonePowerRecursion
public import SKCloneConditionalIntegratedRead
public import SKCloneUniformFiniteDifference

/- BEGIN EXACT SOURCE SKCloneConditionalSlopeRescale.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Classical
namespace SK

variable {F G : ℝ→ℝ} {C : ℝ}

theorem clone_mass_step_dilation (hF : Measurable F) {a : ℝ} (ha : a≠0) (d r : ℝ) :
    massStep d (a*r) (fun x=>F (x/a)) = fun x=>massStep d r F (x/a) := by
  funext x
  have h' : Measurable (fun z : ℝ=>F (z/a)) := hF.comp (measurable_id.div_const a)
  rw [← draw_heat h' d (a*r) x,← draw_heat hF d r (x/a)]
  congr 1
  funext z
  congr 1
  field_simp [ha]

theorem clone_heat_tower_dilation (hF : controlledLog C F) {a : ℝ} (ha : a≠0)
    (w r : ℕ→ℝ) (hw : ∀ i,0≤w i) (l : ℕ) :
    heatTower w (fun i=>a*r i) l (fun x=>F (x/a)) = fun x=>heatTower w r l F (x/a) := by
  induction l generalizing C F with
  | zero => rfl
  | succ l ih =>
    change heatTower w (fun i=>a*r i) l (massStep (w l) (a*r l) (fun x=>F (x/a))) =
      fun x=>heatTower w r l (massStep (w l) (r l) F) (x/a)
    rw [clone_mass_step_dilation hF.1 ha]
    exact ih (heat_step_bound hF (r l) (hw l))

/-- Scale the bias axis, not the branch weights: the perturbed
terminal becomes unit-slope even when a bounded Lipschitz test
increases its slope. This is only a deterministic coordinate change. -/
theorem clone_tilted_terminal_scaled_control (hF : controlledLog C F) (uF : unitSlope F)
    {L : ℝ≥0} (hG : LipschitzWith L G) (hcap : ∀ x,|G x|≤1) {θ : ℝ} (hθ : 0≤θ) :
    let a := 1+θ*(L:ℝ)
    let H := fun x=>F (x/a)+θ*G (x/a)
    controlledLog (C+θ) H ∧ unitSlope H ∧ 0<a := by
  intro a H
  have ha : 1≤a := le_add_of_nonneg_right (mul_nonneg hθ L.coe_nonneg)
  have ha0 : 0<a := zero_lt_one.trans_le ha
  refine ⟨⟨(hF.1.comp (measurable_id.div_const a)).add
    (measurable_const.mul (hG.continuous.measurable.comp (measurable_id.div_const a))),?_⟩,?_,ha0⟩
  · intro x
    have hs : |x/a|≤|x| := by rw [abs_div,abs_of_pos ha0];exact div_le_self (abs_nonneg _) ha
    have hg : |θ*G (x/a)|≤θ := by
      rw [abs_mul,abs_of_nonneg hθ]
      exact mul_le_of_le_one_right hθ (hcap _)
    change |F (x/a)+θ*G (x/a)|≤|x|+(C+θ)
    have h' : |F (x/a)|≤|x|+C := (hF.2 _).trans (add_le_add hs (le_refl _))
    linarith only [abs_add_le (F (x/a)) (θ*G (x/a)),h',hg]
  · intro x y
    have F₀ := uF (x/a) (y/a)
    have G₀ := hG.dist_le_mul (x/a) (y/a)
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos ha0] at G₀
    rw [← sub_div,abs_div,abs_of_pos ha0] at F₀
    have G₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans G₀) hθ
    have he : |x-y|/a+θ*(L*(|x-y|/a))=|x-y| := by
      calc
        _ = a*(|x-y|/a) := by dsimp [a];ring
        _ = _ := by field_simp [ha0.ne']
    change F (x/a)+θ*G (x/a) ≤ F (y/a)+θ*G (y/a)+|x-y|
    linarith only [F₀,G₁,he]

theorem clone_mass_step_translate (hF : Measurable F) (d r u : ℝ) :
    massStep d r (fun x=>F (u+x)) = fun x=>massStep d r F (u+x) := by
  funext x
  have h' : Measurable (fun z : ℝ=>F (u+z)) := hF.comp (measurable_const.add measurable_id)
  rw [← draw_heat h' d r x,← draw_heat hF d r (u+x)]
  simp only [add_assoc]

theorem clone_heat_tower_translate (hF : controlledLog C F) (w r : ℕ→ℝ)
    (hw : ∀ i,0≤w i) (l : ℕ) (u : ℝ) :
    heatTower w r l (fun x=>F (u+x)) = fun x=>heatTower w r l F (u+x) := by
  induction l generalizing C F with
  | zero => rfl
  | succ l ih =>
    change heatTower w r l (massStep (w l) (r l) (fun x=>F (u+x))) =
      fun x=>heatTower w r l (massStep (w l) (r l) F) (u+x)
    rw [clone_mass_step_translate hF.1]
    exact ih (heat_step_bound hF (r l) (hw l))

theorem clone_flow_scale_dilation (β t a : ℝ) (ha : 0≤a) :
    flowScale (a*β) t = a*flowScale β t := by
  unfold flowScale
  rw [show (a*β)^2*(1-t)=a^2*(β^2*(1-t)) from by ring,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

theorem clone_rescaled_suffix_dilation {α : Measure ↥Band} [IsProbabilityMeasure α]
    (hF : controlledLog C F) (β t : ℝ) (k : ℕ) {a : ℝ} (ha : 0<a) (x : ℝ) :
    cloneRescaledSuffixGrid (a*β) α (fun z=>F (z/a)) t k (a*x) =
      cloneRescaledSuffixGrid β α F t k x := by
  unfold cloneRescaledSuffixGrid
  rw [show treeSite (flowScale (a*β) t) k =
      (fun j=>a*treeSite (flowScale β t) k j) from by
        funext j
        unfold treeSite
        rw [clone_flow_scale_dilation β t a ha.le,mul_div_assoc]]
  let w := slabMass (rescaledLaw t α) k
  let v := treeSite (flowScale β t) k
  have hw (j : ℕ) : 0≤w j := measureReal_nonneg
  have e := congrFun (clone_heat_tower_dilation hF ha.ne' w v hw (k+1)) (a*x)
  rw [show (a*x)/a=x from by field_simp [ha.ne']] at e
  exact e

end SK
end
end
#print axioms SK.clone_heat_tower_dilation
#print axioms SK.clone_tilted_terminal_scaled_control

/- END EXACT SOURCE SKCloneConditionalSlopeRescale.lean -/

/- BEGIN EXACT SOURCE SKCloneTrueConditionalPrediction.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Classical
namespace SK

variable {α : Measure ↥Band} [IsProbabilityMeasure α] {F G : ℝ→ℝ} {C β s : ℝ}

def cloneConditionalMeshPrediction (β : ℝ) (α : Measure ↥Band) (F G : ℝ→ℝ)
    (t : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  ∫ z,G (u+z) ∂march (slabMass (rescaledLaw t α) k) (width (flowScale β t) k)
    (k+1) (fun z=>F (u+z))

def cloneConditionalMeshDifference (β : ℝ) (α : Measure ↥Band) (F G : ℝ→ℝ)
    (d t : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (cloneRescaledSuffixGrid β α (fun z=>F z+d*G z) t k u-
    cloneRescaledSuffixGrid β α F t k u)/d

theorem clone_true_conditional_mesh_sandwich (hF : controlledLog C F)
    (hG : Measurable G) (hcap : ∀ x,|G x|≤1) (β t u : ℝ) (k : ℕ)
    {d : ℝ} (hd : 0<d) :
    cloneConditionalMeshPrediction β α F G t k u≤cloneConditionalMeshDifference β α F G d t k u ∧
    cloneConditionalMeshDifference β α F G d t k u≤cloneConditionalMeshPrediction β α F G t k u+d/2 := by
  let w := slabMass (rescaledLaw t α) k
  let r := width (flowScale β t) k
  let H := fun z=>F (u+z)
  let B := fun z=>G (u+z)
  have hH : controlledLog (C+|u|) H := by
    refine ⟨hF.1.comp (measurable_const.add measurable_id),?_⟩
    intro z
    change |F (u+z)|≤|z|+(C+|u|)
    linarith only [hF.2 (u+z),abs_add_le u z]
  have hB : Tame B := ⟨hG.comp (measurable_const.add measurable_id),1,fun _=>hcap _⟩
  have hω : inMass w := fun _=>⟨measureReal_nonneg,measureReal_le_one⟩
  let μ := march w r (k+1) H
  have : IsProbabilityMeasure μ := march_prob hH (fun i=>(hω i).1) r (k+1)
  have e := march_insert hH (tame_mul (tame_const d) hB) hω r (k+1)
  have hp : controlledLog (C+1*d) (fun z=>F z+d*G z) := by
    refine ⟨hF.1.add (measurable_const.mul hG),?_⟩
    intro z
    have h : |d*G z|≤d := by
      rw [abs_mul,abs_of_pos hd]
      exact mul_le_of_le_one_right hd.le (hcap z)
    exact (abs_add_le ..).trans ((add_le_add (hF.2 z) h).trans_eq (by ring))
  have hpred := clone_test_hoeffding (μ:=μ) hB.1.aemeasurable
    (ae_of_all _ (fun z=>abs_le.mp (hcap _))) d
  change (∫ y,d*B y ∂μ) ≤
      heatTower w (fun _=>r) (k+1) (fun y=>F (u+y)+d*G (u+y)) 0-
        heatTower w (fun _=>r) (k+1) H 0 ∧
    Real.exp (heatTower w (fun _=>r) (k+1) (fun y=>F (u+y)+d*G (u+y)) 0-
        heatTower w (fun _=>r) (k+1) H 0) ≤
      ∫ y,Real.exp (d*B y) ∂μ at e
  rw [clone_heat_tower_translate hp _ _ (fun i=>(hω i).1),
    show H=(fun z=>F (u+z)) from rfl,clone_heat_tower_translate hF _ _ (fun i=>(hω i).1)] at e
  simp only [add_zero,integral_const_mul] at e
  have e' := Real.exp_le_exp.mp (e.2.trans hpred)
  let Δ := heatTower w (fun _=>r) (k+1) (fun z=>F z+d*G z) u-
    heatTower w (fun _=>r) (k+1) F u
  let M := ∫ y,B y ∂μ
  change M≤Δ/d ∧ Δ/d≤M+d/2
  have e₀ : d*M≤Δ := e.1
  change Δ≤d*M+d^2/2 at e'
  refine ⟨(le_div_iff₀ hd).mpr ?_,(div_le_iff₀ hd).mpr ?_⟩
  · exact (mul_comm M d).le.trans e₀
  · exact e'.trans_eq (by ring)

/-- Existence of the exact arbitrary-start conditional expectation
limit for every bounded Lipschitz test, uniformly over all initial
biases. This is a direct application of actual finite grid
Jensen/Hoeffding and the verified rescaled heat recursion, not an
assumption of the desired continuum conditional law. -/
theorem clone_true_conditional_prediction_uniform_limit (hF : controlledLog C F) (uF : unitSlope F)
    {L : ℝ≥0} (hG : LipschitzWith L G) (hcap : ∀ x,|G x|≤1)
    {t : ℕ→ℝ} {k : ℕ→ℕ} (ht : Tendsto t atTop (𝓝 s)) (hk : Tendsto k atTop atTop) :
    ∃ P : ℝ→ℝ,TendstoUniformly (fun n=>cloneConditionalMeshPrediction β α F G (t n) (k n)) P atTop := by
  let H (d : ℝ) := fun z=>F z+d*G z
  let a (d : ℝ) := 1+d*(L:ℝ)
  let Hs (d : ℝ) := fun z=>H d (z/a d)
  let Qlim (d : ℝ) (u : ℝ) :=
    (movingValue ((a d)*β) α (Hs d) s ((a d)*u)-movingValue β α F s u)/d
  apply clone_uniform_prediction_of_finite_difference
    (Q:=fun d n=>cloneConditionalMeshDifference β α F G d (t n) (k n)) (Qlim:=Qlim)
  · intro d hd
    have h := clone_tilted_terminal_scaled_control hF uF hG hcap hd.le
    change controlledLog (C+d) (Hs d) ∧ unitSlope (Hs d) ∧ 0<a d at h
    have hH : controlledLog (C+d) (H d) := by
      refine ⟨hF.1.add (measurable_const.mul hG.continuous.measurable),?_⟩
      intro z
      have q : |d*G z|≤d := by rw [abs_mul,abs_of_pos hd];exact mul_le_of_le_one_right hd.le (hcap z)
      exact (abs_add_le ..).trans ((add_le_add (hF.2 z) q).trans_eq (by ring))
    have h₀ := clone_uniform_rescaled_suffix_grid (β:=β) (α:=α) hF uF ht hk
    have h₁ := (clone_uniform_rescaled_suffix_grid (β:=a d*β) (α:=α) h.1 h.2.1 ht hk).comp
      (fun u=>a d*u)
    rw [Metric.tendstoUniformly_iff] at h₀ h₁ ⊢
    intro ε hε
    have e : 0<ε*d/2 := by positivity
    filter_upwards [h₀ _ e,h₁ _ e] with n hn₀ hn₁ u
    have e₀ := hn₀ u
    have e₁ := hn₁ u
    simp only [Function.comp_apply] at e₁
    rw [Real.dist_eq,abs_lt] at e₀ e₁
    change |Qlim d u-cloneConditionalMeshDifference β α F G d (t n) (k n) u|<ε
    unfold Qlim cloneConditionalMeshDifference
    rw [← sub_div,abs_div,abs_of_pos hd,div_lt_iff₀ hd]
    have e₂ := clone_rescaled_suffix_dilation (α:=α) hH β (t n) (k n) h.2.2 u
    change cloneRescaledSuffixGrid (a d*β) α (Hs d) (t n) (k n) (a d*u) =
      cloneRescaledSuffixGrid β α (H d) (t n) (k n) u at e₂
    rw [← e₂]
    rw [abs_lt]
    constructor <;> linarith only [e₀.1,e₀.2,e₁.1,e₁.2]
  · exact fun d hd n u=>clone_true_conditional_mesh_sandwich hF hG.continuous.measurable hcap β (t n) u (k n) hd

end SK
end
end
#print axioms SK.clone_true_conditional_prediction_uniform_limit

/- END EXACT SOURCE SKCloneTrueConditionalPrediction.lean -/

/- BEGIN EXACT SOURCE SKCloneUniformPredictionContinuous.lean -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace SK

/-- The limiting arbitrary-start prediction is continuous even
without any assumed derivative regularity in the bias. Continuity
comes from uniform finite differences of continuous heat prices. -/
theorem clone_uniform_prediction_continuous {A : Type*} [PseudoMetricSpace A]
    (g : ℕ→A→ℝ) (Q : ℝ→ℕ→A→ℝ) (Qlim : ℝ→A→ℝ)
    (hQ : ∀ d>0,TendstoUniformly (Q d) (Qlim d) atTop)
    (hC : ∀ d>0,Continuous (Qlim d))
    (hSandwich : ∀ d>0,∀ n x,g n x≤Q d n x ∧ Q d n x≤g n x+d/2) :
    ∃ G : A→ℝ,Continuous G ∧ TendstoUniformly g G atTop := by
  obtain ⟨G,hG⟩ := clone_uniform_prediction_of_finite_difference g Q Qlim hQ hSandwich
  refine ⟨G,Metric.continuous_iff.mpr ?_,hG⟩
  have bounds (d : ℝ) (hd : 0<d) (x : A) : G x≤Qlim d x ∧ Qlim d x≤G x+d/2 := by
    have h₁ := hG.tendsto_at x
    have h₂ := (hQ d hd).tendsto_at x
    exact ⟨le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall (fun n=>(hSandwich d hd n x).1)),
      le_of_tendsto_of_tendsto h₂ (h₁.add_const _) (Eventually.of_forall (fun n=>(hSandwich d hd n x).2))⟩
  intro x ε hε
  let d := ε/2
  have hd : 0<d := half_pos hε
  obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp (hC d hd).continuousAt
    (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun y hy=>?_⟩
  have e := hcont hy
  rw [Real.dist_eq,abs_lt] at e ⊢
  have b₁ := bounds d hd y
  have b₂ := bounds d hd x
  dsimp only [d] at b₁ b₂
  constructor <;> linarith only [e.1,e.2,b₁.1,b₁.2,b₂.1,b₂.2,hε]

theorem clone_suffix_limit_unit_slope {β : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]
    {F : ℝ→ℝ} {C : ℝ} (hF : controlledLog C F) (hL : unitSlope F) (t : ℝ) :
    unitSlope (movingValue β α F t) := by
  intro x y
  have hx := continuum_limit hF hL (flowScale β t) (rescaledLaw t α) x
  have hy := continuum_limit hF hL (flowScale β t) (rescaledLaw t α) y
  exact le_of_tendsto_of_tendsto hx (hy.add_const _) (Eventually.of_forall (fun k=>
    tower_unit hF hL (fun _=>measureReal_nonneg) (treeSite (flowScale β t) k) (k+1) x y))

theorem clone_suffix_limit_continuous {β : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]
    {F : ℝ→ℝ} {C : ℝ} (hF : controlledLog C F) (hL : unitSlope F) (t : ℝ) :
    Continuous (movingValue β α F t) := by
  let G := movingValue β α F t
  have h : unitSlope G := clone_suffix_limit_unit_slope hF hL t
  refine Metric.continuous_iff.mpr (fun y ε hε=>⟨ε,hε,fun x hxy=>?_⟩)
  have v := h x y
  have w := h y x
  rw [abs_sub_comm y x] at w
  rw [Real.dist_eq] at hxy
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [v,w,hxy]

end SK
end
end
#print axioms SK.clone_uniform_prediction_continuous
#print axioms SK.clone_suffix_limit_continuous

/- END EXACT SOURCE SKCloneUniformPredictionContinuous.lean -/
