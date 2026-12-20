module
public import SKPrinted

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

noncomputable def flips (I : Set ℝ) : (k : ℕ) → Tape n k → ℕ
  | 0, _ => 0
  | k+1, w =>
    let z : Fin n × ℝ × Tape n k := w
    (if z.2.1 ∈ I then 1 else 0) + flips I k z.2.2

def Jumps (I : Set ℝ) (p : History n) := flips I p.count p.tape

theorem flips_le (I : Set ℝ) (k : ℕ) (w : Tape n k) : flips I k w ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    simp only [flips]
    have := ih w.2.2
    split <;> omega

theorem flips_meas {I : Set ℝ} (h : MeasurableSet I) (k : ℕ) :
    Measurable (flips (n := n) I k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    apply measurable_from_prod_countable_right (α := Fin n) (β := ℝ × Tape n k)
    intro i
    exact (Measurable.ite (measurable_fst h) measurable_const measurable_const).add
      (ih.comp measurable_snd)

theorem jumps_meas {I : Set ℝ} (h : MeasurableSet I) :
    Measurable (Jumps (n := n) I) := histories fun _ k => flips_meas h k

structure Window where
  I : Set ℝ
  meas : MeasurableSet I
  u : ℝ

def factor (A : Window) (t : ℝ) := if t ∈ A.I then Real.exp A.u else 1
def mg (A : Window) (p : History n) := Real.exp (A.u * Jumps A.I p)
def tiltK (A : Window) (k : ℕ) (w : Tape n k) := Real.exp (A.u * flips A.I k w)

theorem mg_meas (A : Window) : Measurable (mg (n := n) A) :=
  (measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (jumps_meas A.meas))).exp

theorem tiltK_succ (A : Window) (i : Fin n) (v : ℝ) (k : ℕ) (w : Tape n k) :
    tiltK A (k+1) (i,v,w) = factor A v * tiltK A k w := by
  unfold tiltK factor
  simp only [flips,Nat.cast_add,mul_add,Real.exp_add]
  split <;> simp

theorem tiltK_bound (A : Window) (k : ℕ) (w : Tape n k) :
    tiltK A k w ≤ Real.exp (|A.u| * k) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul (le_abs_self A.u) (Nat.cast_le.mpr (flips_le ..)) (by positivity) (abs_nonneg _)

def tiltedRay (d : Cube n → ℝ) (Γ β s : ℝ) (x y : Cube n) (A : Window)
    (k : ℕ) (w : Tape n k) : ℂ := (tiltK A k w : ℂ) * ray d Γ β s x y [] k w

def tiltedLayer (d : Cube n → ℝ) (Γ β s : ℝ) (x y : Cube n) (A : Window) (k : ℕ) :=
  ∫ w, tiltedRay d Γ β s x y A k w ∂baseTape n β k

def tiltedSum (d : Cube n → ℝ) (Γ β s : ℝ) (x y : Cube n) (A : Window) (k : ℕ) :=
  ∑ b ∈ range k, tiltedLayer d Γ β s x y A b

theorem tilted_int (d : Cube n → ℝ) (Γ : ℝ) {β s : ℝ} (h : s ≤ β) (x y : Cube n)
    (A : Window) (k : ℕ) {B : Type} [MeasurableSpace B] {μ : Measure B} [IsFiniteMeasure μ]
    {z : B → Tape n k} (hz : Measurable z) :
    Integrable (fun a => tiltedRay d Γ β s x y A k (z a)) μ := by
  have g : Measurable (fun a => (tiltK A k (z a):ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ((flips_meas A.meas k).comp hz))).exp
  refine ((ray_int d Γ h x y [] k hz).norm.const_mul (Real.exp (|A.u| * k))).mono'
    (g.mul ((ray_meas d Γ β s x y [] k).comp hz)).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [tiltedRay,norm_mul,Complex.norm_real,tiltK,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (tiltK_bound ..) (norm_nonneg _)

-- REPORTS
end SK
end
end
#check SK.flips_le
#print axioms SK.flips_le
#check SK.flips_meas
#print axioms SK.flips_meas
#check SK.jumps_meas
#print axioms SK.jumps_meas
#check SK.mg_meas
#print axioms SK.mg_meas
#check SK.tiltK_succ
#print axioms SK.tiltK_succ
#check SK.tiltK_bound
#print axioms SK.tiltK_bound
#check SK.tilted_int
#print axioms SK.tilted_int
