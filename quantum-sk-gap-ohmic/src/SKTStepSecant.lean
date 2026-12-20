module
public import SKTYoungLaw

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

def cellAccurate (s ε : ℝ) :=
  ∀ (F : ℝ → ℝ), heatSmooth F → unitSlope F → Measurable F →
    ∀ x d, d ∈ Set.Icc (0:ℝ) 1 →
      |massResponse (gaussianReal 0 1) (fun y => F (x+s*y)) d -
        s^2*(deriv F x ^ 2/2)| ≤ s^2 * ε

theorem step_affine (v : cellAccurate s ε) (h : controlledLog C F) (j : unitSlope F)
    (l : heatSmooth F) (a : d ∈ Set.Icc (0:ℝ) 1) (b : B ∈ Set.Icc (0:ℝ) 1)
    (o : t ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    |massStep ((1-t)*d+t*B) s F x - massStep d s F x - t * clockCell F s d B x| ≤
      t*(s^2*ε) := by
  let m := fun u => (1-u)*d+u*B
  let g := fun u => massStep (m u) s F x - u*clockCell F s d B x
  let A := fun y => massResponse (gaussianReal 0 1) (fun z => F (x+s*z)) (m y)
  have i (y : ℝ) : HasDerivAt g ((B-d)*A y-clockCell F s d B x) y := by
    have z := (cell_variation h (m y) s x).comp y
      ((((hasDerivAt_id' y).const_sub 1).mul_const d).add ((hasDerivAt_id' y).mul_const B))
    have e := z.sub ((hasDerivAt_id' y).mul_const (clockCell F s d B x))
    simpa [A,sub_eq_add_neg,add_comm,mul_comm] using! e
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Set.Icc (0:ℝ) 1) (f:=g) (C:=s^2*ε)
    (f':=fun y => (B-d)*A y - clockCell F s d B x)
    (fun y _ => (i y).hasDerivWithinAt) (fun y hy => ?_) (convex_Icc ..)
    (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩) o
  · simp only [Real.norm_eq_abs,g,m,sub_zero,one_mul,zero_mul,add_zero,abs_of_nonneg o.1] at k
    rwa [sub_right_comm,mul_comm t (s^2*ε)]
  have u := v F l j h.1 x (m y) (by
    have r := convex_Icc (0:ℝ) 1 a b (sub_nonneg.mpr hy.2) hy.1 (sub_add_cancel 1 y)
    exact r)
  rw [Real.norm_eq_abs,clockCell,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (show |B-d| ≤ 1 by
    rw [abs_le];constructor <;> linarith [a.1,a.2,b.1,b.2])).trans u

-- REPORTS
end SK
end
end
#check SK.step_affine
#print axioms SK.step_affine
