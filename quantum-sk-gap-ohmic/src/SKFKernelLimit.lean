module
public import SKFGapSlabs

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


local notation "ν" => gaussianReal (0:ℝ) 1
variable {U : ℕ → ℝ → ℝ} {x σ : ℕ → ℝ} {y : ℝ}

theorem transport_ratio (h : controlledLog C F) (G : ℝ → ℝ) (d s x : ℝ) :
    transportCell F d s G x =
      (∫ z, Real.exp (d*F (x+s*z))*G (x+s*z) ∂ν) / (∫ z, Real.exp (d*F (x+s*z)) ∂ν) := by
  rw [transportCell,heatDraw,tilt_test (heat_light_one h _ _),freeMoment,
    log_draw_mgf (heat_light_one h _ _)]

theorem scored_limit (m : ∀ n, Measurable (U n)) (j : ∀ n, unitSlope (U n))
    (l : ∀ r, Tendsto (fun n => U n (x n+σ n*r)) atTop (𝓝 (F (y+s*r))))
    (e : Tendsto x atTop (𝓝 y)) (v : Tendsto σ atTop (𝓝 s))
    (p : d ∈ Set.Icc (0:ℝ) 1) (g : Continuous G) (b : ∀ z, |G z| ≤ 1) :
    Tendsto (fun n => ∫ r, Real.exp (d*U n (x n+σ n*r))*G (x n+σ n*r) ∂ν)
      atTop (𝓝 (∫ r, Real.exp (d*F (y+s*r))*G (y+s*r) ∂ν)) := by
  have z := l 0
  simp only [mul_zero,add_zero] at z
  obtain ⟨M,h⟩ := z.abs.bddAbove_range
  obtain ⟨B,u⟩ := v.abs.bddAbove_range
  have o := (abs_scaled_light B).2 1
  refine tendsto_integral_of_dominated_convergence
    (fun r => Real.exp M * Real.exp (1*|B*r|)) (fun n => ?_) (o.const_mul _) (fun n => ?_)
    (Eventually.of_forall fun r => ((l r).const_mul d).rexp.mul
      ((g.tendsto _).comp (e.add (v.mul_const r))))
  · apply Measurable.aestronglyMeasurable
    have := g.measurable
    fun_prop
  filter_upwards with r
  rw [Real.norm_eq_abs,abs_mul,Real.abs_exp,←Real.exp_add]
  apply (mul_le_of_le_one_right (Real.exp_pos _).le (b _)).trans
  apply Real.exp_le_exp.mpr
  have a := j n (x n+σ n*r) (x n)
  rw [add_sub_cancel_left] at a
  have w : |U n (x n)| ≤ M := h ⟨n,rfl⟩
  have c : |σ n*r| ≤ |B*r| := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right ((show |σ n| ≤ B from u ⟨n,rfl⟩).trans (le_abs_self _))
      (abs_nonneg _)
  have t := mul_le_mul_of_nonneg_left a p.1
  nlinarith [p.1,p.2,le_abs_self (U n (x n)),abs_nonneg (U n (x n)),abs_nonneg (σ n*r)]

theorem transport_limit (a : ∀ n, ∃ C, controlledLog C (U n)) (h : controlledLog C F)
    (j : ∀ n, unitSlope (U n))
    (l : ∀ r, Tendsto (fun n => U n (x n+σ n*r)) atTop (𝓝 (F (y+s*r))))
    (e : Tendsto x atTop (𝓝 y)) (v : Tendsto σ atTop (𝓝 s))
    (p : d ∈ Set.Icc (0:ℝ) 1) (g : Continuous G) (b : ∀ z, |G z| ≤ 1) :
    Tendsto (fun n => transportCell (U n) d (σ n) G (x n)) atTop
      (𝓝 (transportCell F d s G y)) := by
  choose A w using a
  have r {G : ℝ → ℝ} := scored_limit (G:=G) (fun n => (w n).1) j l e v p
  have t := r (G:=fun _ => 1) continuous_const (by simp)
  simp only [mul_one] at t
  rw [transport_ratio h]
  exact ((r g b).div t (integral_exp_pos ((heat_light_one h s y).2 d)).ne').congr'
    (Eventually.of_forall fun n => (transport_ratio (w n) G d _ _).symm)

theorem transport_continuous (h : controlledLog C F) (a : heatSmooth F)
    (p : d ∈ Set.Icc (0:ℝ) 1) (g : Continuous G) (b : ∀ z, |G z| ≤ 1) (s : ℝ) :
    Continuous (transportCell F d s G) := by
  apply continuous_iff_seqContinuous.mpr
  intro x y t
  exact transport_limit (U:=fun _ => F) (σ:=fun _ => s) (fun _ => ⟨_,h⟩) h
    (fun _ => square_unit (heat_square a))
    (fun r => ((smooth_continuous (heat_square a)).tendsto _).comp (t.add_const _))
    t tendsto_const_nhds p g b
-- REPORTS
end SK
end
end
#check SK.transport_ratio
#print axioms SK.transport_ratio
#check SK.scored_limit
#print axioms SK.scored_limit
#check SK.transport_limit
#print axioms SK.transport_limit
#check SK.transport_continuous
#print axioms SK.transport_continuous
