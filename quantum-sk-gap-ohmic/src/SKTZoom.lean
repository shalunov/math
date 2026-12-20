module
public import SKTReadContact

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


def zoom (F : ℝ → ℝ) (s x y : ℝ) := (F (x+s*y) - F x)/s

theorem zoom_unit (j : unitSlope F) (p : 0 < s) (x y : ℝ) : |zoom F s x y| ≤ |y| := by
  rw [zoom,abs_div,abs_of_pos p,div_le_iff₀ p,show |y| * s=|s*y| by rw [abs_mul,abs_of_pos p,mul_comm]]
  have a := j (x+s*y) x
  have b := j x (x+s*y)
  rw [add_sub_cancel_left] at a
  rw [sub_add_cancel_left,abs_neg] at b
  rw [abs_le];constructor <;> linarith

theorem zoom_limit {U : ℕ → ℝ → ℝ} {s x : ℕ → ℝ}
    (p : ∀ n, 0 < s n) (q : Tendsto s atTop (𝓝 0)) (a : ∀ n, heatSmooth (U n))
    (e : Tendsto (fun n => deriv (U n) (x n)) atTop (𝓝 u)) (y : ℝ) :
    Tendsto (fun n => zoom (U n) (s n) (x n) y) atTop (𝓝 (u*y)) := by
  have b : Tendsto (fun n => s n*y) atTop (𝓝 0) := by simpa using q.mul_const y
  have c : Tendsto (fun n => s n*y^2*(1/2+|s n*y|)) atTop (𝓝 0) := by
    simpa using (q.mul_const (y^2)).mul (b.abs.const_add ((1:ℝ)/2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (e.mul_const y) (show Tendsto (fun n => deriv (U n) (x n)*y+s n*y^2*(1/2+|s n*y|))
      atTop (𝓝 (u*y)) by simpa using (e.mul_const y).add c)
  · filter_upwards [b.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)|<1))] with n hn
    rw [zoom,le_div_iff₀ (p n)]
    linarith [(jet_secant (a n (x n)) hn.le).1]
  filter_upwards [b.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)|<1))] with n hn
  have v := (jet_secant (a n (x n)) hn.le).2
  rw [zoom,div_le_iff₀ (p n)]
  unfold jetError at v
  linarith

theorem zoom_light (a : Measurable F) (j : unitSlope F) (p : 0 < s) (x : ℝ) :
    lightLog (gaussianReal 0 1) (zoom F s x) := by
  have i : lightLog (gaussianReal 0 1) abs := by simpa using abs_scaled_light 1
  refine light_dom (B:=0) i (by unfold zoom; fun_prop) ?_
  intro y
  simpa using zoom_unit j p x y

-- REPORTS
end SK
end
end
#check SK.zoom_unit
#print axioms SK.zoom_unit
#check SK.zoom_limit
#print axioms SK.zoom_limit
#check SK.zoom_light
#print axioms SK.zoom_light
