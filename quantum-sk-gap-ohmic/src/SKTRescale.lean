module
public import SKTMinimum

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def timeMap (t : ℝ) (z : ↥Band) : ↥Band :=
  ⟨max (-1:ℝ) (min 1 ((z.val-t)/(1-t))),le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩

theorem time_meas (t : ℝ) : Measurable (timeMap t) := by
  unfold timeMap
  fun_prop

theorem time_zero : timeMap 0 = id := by
  funext z
  exact Subtype.ext (by simp [timeMap,min_eq_right z.property.2,max_eq_right z.property.1])

theorem time_eval (h : t < 1) (p : t ≤ z.val) :
    (timeMap t z).val = (z.val-t)/(1-t) := by
  have e : 0 ≤ (z.val-t)/(1-t) := div_nonneg (by linarith) (by linarith)
  have u : (z.val-t)/(1-t) ≤ 1 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith [z.property.2])
  exact (congrArg (max (-1:ℝ)) (min_eq_right u)).trans (max_eq_right (by linarith))

theorem time_after (h : t < 1) (p : z.val ≤ t) : (timeMap t z).val ≤ 0 :=
  max_le (by norm_num) ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p) (by linarith)))

theorem time_mono (h : t < 1) {y : ↥Band} (p : y.val ≤ z.val) :
    (timeMap t y).val ≤ (timeMap t z).val :=
  max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right p t) (by linarith)))

def rescaledLaw (t : ℝ) (α : Measure ↥Band) := α.map (timeMap t)

instance rescaled_prob [IsProbabilityMeasure α] (t : ℝ) :
    IsProbabilityMeasure (rescaledLaw t α) :=
  ((Measure.isProbabilityMeasure_map_iff (time_meas _).aemeasurable).2 inferInstance)

theorem rescaled_cell (t : ℝ) (α : Measure ↥Band) (k j : ℕ) :
    slabMass (rescaledLaw t α) k j =
      α.real {y | (timeMap t y).val < level k (j+1)} := by
  rw [slabMass,rescaledLaw,Measure.real_def,Measure.map_apply (time_meas _)
    (measurableSet_lt measurable_subtype_coe measurable_const)]
  rfl

def flowScale (β t : ℝ) := Real.sqrt (β^2*(1-t))

def backwardHeat (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (t : ℝ) :=
  continuumHeat (flowScale β t) (rescaledLaw t α) (terminalLog Γ β X 1)

theorem backward_initial (hb : 0 < β) (Γ : ℝ) (X : Kern) (α : Measure ↥Band) :
    backwardHeat Γ β X α 0 0 = continuumNum Γ β X α := by
  simp [backwardHeat,rescaledLaw,time_zero,flowScale,Real.sqrt_sq hb.le,continuumNum]

theorem backward_mesh (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (t x : ℝ) :
    Tendsto (fun k => heatTower (slabMass (rescaledLaw t α) k)
      (treeSite (flowScale β t) k) (k+1) (terminalLog Γ β X 1) x) atTop
      (𝓝 (backwardHeat Γ β X α t x)) :=
  continuum_limit (terminal_controlled hg hb X) (terminal_unit hg hb X 1) _ _ _

theorem backward_unit (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (t : ℝ) : unitSlope (backwardHeat Γ β X α t) := by
  intro x y
  exact le_of_tendsto_of_tendsto (backward_mesh hg hb X α t x)
    ((backward_mesh hg hb X α t y).add_const _) (Eventually.of_forall fun k =>
      tower_unit (w:=slabMass (rescaledLaw t α) k) (terminal_controlled hg hb X)
        (terminal_unit hg hb X 1) (fun _ => measureReal_nonneg) _ _ x y)

-- REPORTS
end SK
end
end
#check SK.time_meas
#print axioms SK.time_meas
#check SK.time_zero
#print axioms SK.time_zero
#check SK.time_eval
#print axioms SK.time_eval
#check SK.time_after
#print axioms SK.time_after
#check SK.time_mono
#print axioms SK.time_mono
#check SK.rescaled_cell
#print axioms SK.rescaled_cell
#check SK.backward_initial
#print axioms SK.backward_initial
#check SK.backward_mesh
#print axioms SK.backward_mesh
#check SK.backward_unit
#print axioms SK.backward_unit
