module
public import SKTExpLoss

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


variable {σ ε R K L Y J : ℝ}

variable {W : massPath}
structure shortStep (s t ε B : ℝ) : Prop where
  start : 0 ≤ t
  half : t ≤ 1/2
  shift : t ≤ ε
  cap : ε ≤ 1
  cost : s^2 ≤ B
  bound : 6*B*t ≤ 1
  ready : cellAccurate s ε

theorem signed_step {D : ℝ} (o : shortStep s t ε B) (q : σ = 1 ∨ σ = -1)
    (a : d ∈ Set.Icc (0:ℝ) 1) (b : D ∈ Set.Icc (0:ℝ) 1) (e : p=(1-t)*d+t*D)
    (h : controlledLog C F) (j : unitSlope F) (l : heatSmooth F) (v : controlledLog L G)
    (i : ∀ x, |G x-F x| ≤ B*t) (x : ℝ)
    (y : |massStep p s G x-massStep d s F x| ≤ B*t) :
    Real.exp (2*σ*(massStep p s G x-massStep d s F x)) ≤
      (∫ z, Real.exp (2*σ*(G (x+s*z)-F (x+s*z))) ∂heatDraw F d s x) +
      (2*σ*t*clockCell F s d D x + flowLoss B*ε*t*s^2) := by
  have t0 := o.start
  have t1 := o.half
  have m : p ∈ Set.Icc (0:ℝ) 1 := by
    rw [e];exact convex_Icc (0:ℝ) 1 a b (by linarith : 0 ≤ 1-t) t0 (sub_add_cancel ..)
  have A := heat_light_one h s x
  have V := heat_light_one v s x
  have w := tilted_young A V ⟨V.1.sub A.1,B*t,fun z => i _⟩ m q d
  rw [show freeMoment (gaussianReal 0 1) (fun z => F (x+s*z)) = fun p => massStep p s F x from funext fun p => draw_heat h.1 p s x] at w
  dsimp only at w
  simp_rw [draw_heat v.1] at w
  rw [mul_assoc 2 σ (massStep _ _ _ _ - _)]
  refine w.trans ?_
  apply add_le_add_right
  have z := fun {u : ℝ} => step_affine (t:=u) o.ready h j l a b
  have r := clock_cell_bound l a b s x
  have k := tilt_ceil (M:=fun p => massStep p s F x) a b t0 t1 o.shift r e (fun u g => z g x)
  rw [show 2*σ*t*clockCell F s d D x=2*t*(σ*clockCell F s d D x) by ring,mul_assoc 2 σ]
  apply flow_cost_bound t0 o.shift o.cap o.cost o.bound _ _ _ k
  · rcases q with rfl|rfl <;> simpa using r
  · rw [abs_mul,show |σ|=1 by rcases q with rfl|rfl <;> simp,one_mul]; exact y
  have u := z (u:=t) ⟨t0,by linarith⟩ x
  rw [← e] at u
  rw [mul_left_comm t σ,← mul_sub,abs_mul]
  rcases q with rfl|rfl <;> simpa using u

-- REPORTS
end SK
end
end
#check SK.signed_step
#print axioms SK.signed_step
