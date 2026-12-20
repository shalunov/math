module
public import SKTwoReplica

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {V f g : P → ℝ}
variable {b : P → ℝ} {F : ι → P → ℝ} {a c u v : ι → ℝ}
variable {κ : Type} [Fintype κ] {G : κ → P → ℝ}

def axes (t : ℝ) : ι ⊕ κ → ℝ := Sum.elim (fun _ => Real.cos t) (fun _ => Real.sin t)
def speeds (t : ℝ) : ι ⊕ κ → ℝ := Sum.elim (fun _ => -Real.sin t) (fun _ => Real.cos t)
def renorm (a : ι → ℝ) := fun i => -(a i ^ 2 / 2)
def counter (t : ℝ) (i : ι ⊕ κ) := -(speeds t i * axes t i)
def rotateV (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (G : κ → P → ℝ) (t : ℝ) :=
  gValue μ b (Sum.elim F G) (axes t) (renorm (axes t))

omit [Fintype ι] [Fintype κ] in
theorem axes_diff (t : ℝ) (i : ι ⊕ κ) :
    HasDerivAt (fun x => axes x i) (speeds t i) t := by
  cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

omit [Fintype ι] [Fintype κ] in
theorem renorm_diff (t : ℝ) (i : ι ⊕ κ) :
    HasDerivAt (fun x => renorm (axes x) i) (counter t i) t := by
  unfold renorm counter
  convert (((axes_diff t i).pow 2).div_const 2).neg using 1
  all_goals try rfl
  norm_num
  ring

omit [Fintype ι] [Fintype κ] in
theorem combined_tame (k : ∀ i, Tame (F i)) (l : ∀ i, Tame (G i)) :
    ∀ i, Tame (Sum.elim F G i) := by
  rintro (i|i)
  · exact k i
  · exact l i

theorem rotate_deriv (h : Tame b) (k : ∀ i, Tame (F i)) (l : ∀ i, Tame (G i)) (t : ℝ) :
    HasDerivAt (rotateV μ b F G) (∫ g, gSlope μ b (Sum.elim F G) (axes t)
      (renorm (axes t)) (speeds t) (counter t) g ∂white (ι ⊕ κ)) t :=
  g_value_diff h (combined_tame k l) axes_diff renorm_diff
    (fun i => by cases i <;> simp [speeds] <;> fun_prop)
    (fun i => by cases i <;> simp [counter,speeds,axes] <;> fun_prop) t

omit [MeasurableSpace P] in
theorem rotated_cov
    (r : ∀ p q, ∑ i, G i p * G i q ≤ ∑ i, F i p * F i q)
    {t : ℝ} (ht : t ∈ Icc 0 (Real.pi/2)) (p q : P) :
    0 ≤ ∑ i, counter t i * Sum.elim F G i p * Sum.elim F G i q := by
  have s := Real.sin_nonneg_of_mem_Icc (show t ∈ Icc 0 Real.pi from
    ⟨ht.1,ht.2.trans (by linarith [Real.pi_pos])⟩)
  have c := Real.cos_nonneg_of_mem_Icc (show t ∈ Icc (-(Real.pi/2)) (Real.pi/2)
    from ⟨le_trans (by linarith [Real.pi_pos]) ht.1,ht.2⟩)
  simp only [Fintype.sum_sum_type,counter,speeds,axes,Sum.elim_inl,Sum.elim_inr,
    mul_assoc,← Finset.mul_sum]
  convert mul_nonneg (mul_nonneg s c) (sub_nonneg.mpr (r p q)) using 1
  all_goals try rfl
  all_goals ring

theorem rotation_mono (h : Tame b) (k : ∀ i, Tame (F i)) (l : ∀ i, Tame (G i))
    (r : ∀ p q, ∑ i, G i p * G i q ≤ ∑ i, F i p * F i q) :
    MonotoneOn (rotateV μ b F G) (Icc 0 (Real.pi/2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (continuous_iff_continuousAt.mpr fun x => (rotate_deriv h k l x).continuousAt).continuousOn
    (fun x _ => (rotate_deriv h k l x).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(rotate_deriv h k l t).deriv]
  exact slope_nonneg h (combined_tame k l) _ _ _ _ (fun _ => rfl)
    (rotated_cov r (interior_subset ht))

-- REPORTS
end SK
end
end
#check SK.axes_diff
#print axioms SK.axes_diff
#check SK.renorm_diff
#print axioms SK.renorm_diff
#check SK.combined_tame
#print axioms SK.combined_tame
#check SK.rotate_deriv
#print axioms SK.rotate_deriv
#check SK.rotated_cov
#print axioms SK.rotated_cov
#check SK.rotation_mono
#print axioms SK.rotation_mono
