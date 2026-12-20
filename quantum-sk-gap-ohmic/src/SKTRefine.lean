module
public import SKTHeatModulus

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


def repeatMass (m : ℕ) (w : ℕ → ℝ) (i : ℕ) := w (i/m)

theorem repeat_index (w : ℕ → ℝ) (l : ℕ) (h : k < m) :
    repeatMass m w (l*m+k) = w l := by
  rw [Nat.mul_comm l m]
  simp [repeatMass,Nat.mul_add_div (by omega : 0 < m),Nat.div_eq_of_lt h]

theorem tower_partial (h : controlledLog C F) (a : ∀ j, 0 ≤ w j)
    (l : ℕ) (p : k ≤ m) (e : t^2 = (k:ℝ)*s^2) :
    heatTower (repeatMass m w) (fun _ => s) (l*m+k) F =
    heatTower (repeatMass m w) (fun _ => s) (l*m) (massStep (w l) t F) := by
  induction k generalizing F C t with
  | zero =>
    have b : t = 0 := by simp at e; exact e
    rw [b,step_zero,Nat.add_zero]
  | succ k ih =>
    change heatTower (repeatMass m w) (fun _ => s) (l*m+k)
      (massStep (repeatMass m w (l*m+k)) s F) = _
    have v : (Real.sqrt k * s)^2 = (k:ℝ)*s^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
    rw [repeat_index w l (by omega : k < m),ih (heat_step_bound h s (a l)) (by omega) v,
      combine_step h (a l) (t:=t) (by rw [v,e]; push_cast;ring)]

theorem tower_refine (h : controlledLog C F) (a : ∀ j, 0 ≤ w j)
    (l : ℕ) (e : t^2 = (m:ℝ)*s^2) :
    heatTower (repeatMass m w) (fun _ => s) (l*m) F =
    heatTower w (fun _ => t) l F := by
  induction l generalizing C F with
  | zero => simp [heatTower]
  | succ l ih =>
    rw [Nat.succ_mul,tower_partial h a l le_rfl e, ih (heat_step_bound h t (a l))]
    rfl

theorem tower_le {v : ℕ → ℝ} (h : controlledLog C F) (g : controlledLog B G)
    (a : ∀ i, 0 ≤ w i) (b : ∀ i, w i ≤ v i) (r : ℕ → ℝ)
    (l : ℕ) {E : ℝ} (u : ∀ y, F y ≤ G y + E) (x : ℝ) :
    heatTower w r l F x ≤ heatTower v r l G x + E := by
  induction l generalizing C F B G with
  | zero => exact u x
  | succ l ih =>
    exact ih (heat_step_bound h (r l) (a l)) (heat_step_bound g (r l) ((a l).trans (b l)))
      (fun _ => step_shift_order h g (a l) (b l) (fun _ => u _))

-- REPORTS
end SK
end
end
#check SK.repeat_index
#print axioms SK.repeat_index
#check SK.tower_partial
#print axioms SK.tower_partial
#check SK.tower_refine
#print axioms SK.tower_refine
#check SK.tower_le
#print axioms SK.tower_le
