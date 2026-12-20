module
public import SKTGlobalBound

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


theorem segment_parameter (a : t < 1) (e : p ∈ Set.Icc t 1) :
    (p-t)/(1-t) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr e.1) (by linarith),
    (div_le_one (by linarith)).mpr (sub_le_sub_right e.2 _)⟩

theorem move_rebase (α : Measure ↥Band) (u : ↥Band) (ht : t ∈ Set.Ico (0:ℝ) 1)
    (e : p ∈ Set.Icc t 1) :
    pointMove (pointMove α u t) u ((p-t)/(1-t)) = pointMove α u p := by
  let y := (p-t)/(1-t)
  have h : y ∈ Set.Icc (0:ℝ) 1 := segment_parameter ht.2 e
  have j : y*(1-t) = p-t := div_mul_cancel₀ _ (by linarith [ht.2])
  have v : ENNReal.ofReal (1-y) * ENNReal.ofReal (1-t) = ENNReal.ofReal (1-p) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h.2)]
    congr 1
    linarith
  have b : ENNReal.ofReal (1-y) * ENNReal.ofReal t + ENNReal.ofReal y = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h.2),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr h.2) ht.1) h.1]
    congr 1
    linarith
  unfold pointMove
  rw [smul_add,smul_smul,smul_smul,add_assoc,← add_smul,v,b]

def meshLine (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (u : ↥Band) (k : ℕ) (t : ℝ) :=
  numeratorSteps Γ β X (pointMove α u t) k

def lineRate (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (u : ↥Band) (k : ℕ) (t : ℝ) :=
  meshResponse Γ β X (pointMove α u t) u k / (1-t)

theorem mesh_right [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) (k : ℕ) (a : t ∈ Set.Ico (0:ℝ) 1) :
    HasDerivWithinAt (meshLine Γ β X α u k) (lineRate Γ β X α u k t) (Set.Ici t) t := by
  have := move_prob (α:=α) u ⟨a.1,a.2.le⟩
  have v := segment_slope_iff.mp (mesh_first_variation (α:=pointMove α u t) hg hb X u k)
  have r : Tendsto (fun p => (p-t)/(1-t)) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h : Continuous (fun p => (p-t)/(1-t)) := by fun_prop
      simpa using (h.continuousWithinAt (x:=t) (s:=Set.Ioi t)).tendsto
    filter_upwards [self_mem_nhdsWithin] with p h
    exact div_pos (sub_pos.mpr h) (sub_pos.mpr a.2)
  rw [hasDerivWithinAt_iff_tendsto_slope,show Set.Ici t \ {t} = Set.Ioi t from by
    ext y; simp [lt_iff_le_and_ne]]
  apply ((v.comp r).div_const (1-t)).congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds a.2)] with y hy e
  simp only [Function.comp_apply,move_start,move_rebase α u a (show y ∈ Set.Icc t 1 from
    ⟨(show t < y from hy).le,e.le⟩),slope_def_field,meshLine]
  rw [div_div_eq_mul_div, mul_div_right_comm,mul_div_cancel_right₀ _ (sub_ne_zero.mpr a.2.ne')]

-- REPORTS
end SK
end
end
#check SK.segment_parameter
#print axioms SK.segment_parameter
#check SK.move_rebase
#print axioms SK.move_rebase
#check SK.mesh_right
#print axioms SK.mesh_right
