module
public import SKChapterThree

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
open Matrix
variable {Γ β : ℝ} (x y : Cube n)

def pinned (β : ℝ) := {p : History n | spinPath p 0 = x ∧ spinPath p (β/2) = y}

theorem pinned_meas (β : ℝ) : MeasurableSet (pinned x y β) :=
  (measurableSet_eq_fun ((measurable_pi_apply 0).comp spin_meas) measurable_const).inter
    (measurableSet_eq_fun ((measurable_pi_apply (β/2)).comp spin_meas) measurable_const)

def atSign (x q : Cube n) : ℂ := if q = x then 1 else 0

def pinPlan (β : ℝ) (m : Plan n) : Plan n :=
  (0,atSign x) :: (m ++ [(β/2,atSign y)])

theorem pin_order {m : Plan n} (h : ordered (β/2) 0 m) :
    ordered (β/2) 0 (pinPlan x y β m) :=
  ⟨le_rfl,order_split 0 (β/2) (β/2) (r := [(β/2,atSign y)]) h ⟨le_rfl,le_rfl⟩⟩

theorem pin_observe (β : ℝ) (p : History n) (m : Plan n) :
    observe (spinPath p) (pinPlan x y β m) =
      (pinned x y β).indicator (fun _ => observe (spinPath p) m) p := by
  by_cases a : spinPath p 0 = x <;> by_cases b : spinPath p (β/2) = y <;>
    simp [pinPlan,observe,observe_append,atSign,pinned,a,b]

theorem pin_matrix (d : Cube n → ℝ) (Γ β : ℝ) (m : Plan n) :
    markedM d Γ (β/2) 0 (pinPlan x y β m) =
      diagonal (atSign x) * (markedM d Γ (β/2) 0 m * diagonal (atSign y)) := by
  rw [pinPlan,markedM,propM_same,one_mul,marked_split d Γ _ (β/2),
    markedM,propM_same,one_mul,markedM,propM_same,mul_one]

theorem pin_trace (A B : Mat (Cube n)) :
    trace (diagonal (atSign x) * (A * diagonal (atSign y)) * star B) =
    A x y * star (B x y) := by
  rw [Matrix.trace]
  rw [Finset.sum_eq_single x]
  · rw [diag_apply,Matrix.mul_apply,Finset.sum_eq_single y]
    · rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply]
      simp [atSign]
    · intro i _ hi
      rw [Matrix.diagonal_mul,Matrix.mul_diagonal];simp [atSign,hi]
    simp
  · intro i _ hi
    rw [diag_apply,Matrix.mul_apply]
    exact sum_eq_zero fun j _ => by rw [Matrix.diagonal_mul];simp [atSign,hi]
  simp

theorem pinned_mark (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β)
    {m r : Plan n} (a : ordered (β/2) 0 m) (b : ordered (β/2) 0 r) :
    (∫ p, observe (spinPath p) (pinPlan x y β m ++ mirror β r) ∂gibbsLoops d Γ β) =
      markedM d Γ (β/2) 0 m x y * star (markedM d Γ (β/2) 0 r x y) / partition (basis d Γ) β := by
  rw [mirror_trace d hg hb (pin_order x y a) b,pin_matrix,pin_trace]

-- REPORTS
end SK
end
end
#check SK.pinned_meas
#print axioms SK.pinned_meas
#check SK.pin_order
#print axioms SK.pin_order
#check SK.pin_observe
#print axioms SK.pin_observe
#check SK.pin_matrix
#print axioms SK.pin_matrix
#check SK.pin_trace
#print axioms SK.pin_trace
#check SK.pinned_mark
#print axioms SK.pinned_mark
