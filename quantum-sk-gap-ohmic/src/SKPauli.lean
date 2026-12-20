module
public import SKEntryJet

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
def modMat (A : Mat (Cube n)) : Mat (Cube n) := of fun x y => (‖A x y‖ : ℂ)
def monUnit (A : Mat (Cube n)) : Prop := star (modMat A) * modMat A = 1
def stringUnit (A : Mat (Cube n)) : Prop := ∀ B, monUnit B → monUnit (A * B)

theorem mon_one : monUnit (1 : Mat (Cube n)) := by
  have e : modMat (1 : Mat (Cube n)) = 1 := by
    ext x y
    simp only [modMat,Matrix.of_apply,Matrix.one_apply];split <;> simp
  simp [monUnit,e]

theorem string_one : stringUnit (1 : Mat (Cube n)) := by
  intro B h; simpa using h

theorem string_prod {A B : Mat (Cube n)} (ha : stringUnit A) (hb : stringUnit B) :
    stringUnit (A*B) := by
  intro D hd;rw [Matrix.mul_assoc]; exact ha _ (hb _ hd)

theorem string_mon {A : Mat (Cube n)} (ha : stringUnit A) : monUnit A := by
  simpa using ha 1 mon_one

theorem string_phase {A : Mat (Cube n)} (ha : stringUnit A) {z : ℂ} (hz : ‖z‖ = 1) :
    stringUnit (z • A) := by
  intro B h
  rw [Matrix.smul_mul]
  have e : modMat (z • (A*B)) = modMat (A*B) := by
    ext x y
    simp [modMat,hz]
  unfold monUnit
  rw [e];exact ha B h

theorem string_X (i : Fin n) : stringUnit (X i) := by
  intro B h
  have e : modMat (X i * B) = X i * modMat B := by
    ext x y
    simp [modMat,X_left]
  unfold monUnit
  rw [e];exact iso_mul (by rw [X_star,X_sq]) h

theorem string_Z (i : Fin n) : stringUnit (Z i) := by
  intro B h
  have e : modMat (Z i * B) = modMat B := by
    ext x y
    simp [modMat,Z,Micro.sign,Matrix.diagonal_mul]
    split <;> simp
  unfold monUnit
  rw [e];exact h

theorem string_Y (i : Fin n) : stringUnit (Y i) :=
  string_phase (string_prod (string_Z i) (string_X i)) (by simp)

def traceJet (Γ β : ℝ) (A : Mat (Cube n)) (es : List (Pair n)) (J : Bonds n) : ℂ :=
  ∑ x, ∑ y, entryJet Γ β x y es J * A y x

variable {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (A : Mat (Cube n)) (es : List (Pair n)) (J : Bonds n)
include hg hb

theorem trace_nil :
    traceJet Γ β A [] J = trace (energyExp (ham (potential J) Γ) (-β) * A) := by
  simp only [traceJet,entry_zero hg hb,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

theorem trace_bond_deriv (e : Pair n) :
    HasDerivAt (fun t => traceJet Γ β A es (shiftJ J e t))
      (traceJet Γ β A (e::es) J) 0 :=
  HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
    (entry_bond_deriv hg hb x y es J e).mul_const (A y x)

theorem trace_slot_bound (ha : monUnit A) : ‖traceJet Γ β A es J‖ ≤
    partition (basis (potential J) Γ) β * slotCost n β ^ es.length := by
  let T := energyExp (ham (potential J) Γ) (-β)
  have q := (Complex.re_le_norm (trace (T * modMat A))).trans
    (one_hot (β := β) (basis (potential J) Γ) (by simp) ha)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right q (pow_nonneg (slot_nn n hb) es.length))
  simp only [traceJet,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,
    modMat,Matrix.of_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_))
  rw [norm_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (entry_bound hg hb x y es J) (norm_nonneg _)

-- REPORTS
end SK
end
end
#check SK.mon_one
#print axioms SK.mon_one
#check SK.string_one
#print axioms SK.string_one
#check SK.string_prod
#print axioms SK.string_prod
#check SK.string_mon
#print axioms SK.string_mon
#check SK.string_phase
#print axioms SK.string_phase
#check SK.string_X
#print axioms SK.string_X
#check SK.string_Z
#print axioms SK.string_Z
#check SK.string_Y
#print axioms SK.string_Y
#check SK.trace_nil
#print axioms SK.trace_nil
#check SK.trace_bond_deriv
#print axioms SK.trace_bond_deriv
#check SK.trace_slot_bound
#print axioms SK.trace_slot_bound
