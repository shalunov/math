module
public import SKAmpConvex

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {V f g : P → ℝ}

theorem expo_shift_lower (hv : Tame V) (hf : Tame f) :
    expoE μ V f ≤ Real.log (expoZ μ (fun p => V p + f p)) - Real.log (expoZ μ V) := by
  let Z := expoZ μ V
  let W := expoZ μ (fun p => V p + f p)
  let d := Real.log W - Real.log Z
  have z : 0 < Z := expo_pos hv
  have w : 0 < W := expo_pos (tame_add hv hf)
  have j (p) : Real.exp (V p) * f p + (1-d) * Real.exp (V p) ≤
      Real.exp (V p + f p) * (Z/W) := by
    have r := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f p-d)) (Real.exp_pos (V p)).le
    rw [Real.exp_sub,show Real.exp d = W/Z from by unfold d;rw [Real.exp_sub,Real.exp_log w,Real.exp_log z],div_div_eq_mul_div] at r
    rw [Real.exp_add]
    convert r using 1
    all_goals try rfl
    all_goals ring
  have e := integral_mono ((expo_int (μ:=μ) hv hf).add
    ((tame_int (tame_exp hv)).const_mul (1-d)))
    ((tame_int (tame_exp (tame_add hv hf))).mul_const (Z/W)) j
  simp only [Pi.add_apply] at e
  rw [integral_add (expo_int hv hf) ((tame_int (tame_exp hv)).const_mul _),
    integral_const_mul,integral_mul_const] at e
  change _ + (1-d) * Z ≤ W * (Z/W) at e
  rw [mul_div_cancel₀ _ w.ne'] at e
  apply (div_le_iff₀ z).mpr
  change _ ≤ d * Z
  linarith

def ringFree (Γ β : ℝ) (X : Kern) :=
  Real.log (expoZ (freeLoops 1 Γ β) (localMark β X))

def ringFixed (Γ β : ℝ) (X D : Kern) :=
  ∀ J : Kern, expoE (freeLoops 1 Γ β) (localMark β X) (localMark β J) = inner ℝ J D

variable {Γ β : ℝ} {X D : Kern}

theorem single_support (hg : 0 ≤ Γ) (hb : 0 < β) (q : ringFixed Γ β X D) (Y : Kern) :
    inner ℝ (Y-X) D ≤ ringFree Γ β Y - ringFree Γ β X := by
  have := free_prob hg hb 1
  have a := expo_shift_lower (μ:=freeLoops 1 Γ β) (local_tilt_tame β X 1)
    (local_tilt_tame β (Y-X) 1)
  have e : (fun p : History 1 => localMark β X p + localMark β (Y-X) p) = localMark β Y := by
    funext p
    simp [localMark,inner_sub_left]
  rw [q,e] at a
  exact a

def circleScale (β l : ℝ) := β^2*l^2/4
def ringState (Γ β l : ℝ) (D : Kern) :=
  ringFixed Γ β ((2*circleScale β l) • D) D ∧
    ampLimit Γ β l = ringFree Γ β ((2*circleScale β l) • D) - circleScale β l * ‖D‖^2

theorem ring_comparison (hg : 0 ≤ Γ) (hb : 0 < β) {s t : ℝ} {C D : Kern}
    (p : ringState Γ β s C) (q : ringState Γ β t D) :
    (circleScale β t - circleScale β s)*‖C‖^2 - circleScale β t * ‖D-C‖^2 ≤
      ampLimit Γ β t - ampLimit Γ β s := by
  have r := single_support hg hb p.1 ((2*circleScale β t) • D)
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at r
  rw [q.2,p.2,norm_sub_sq_real]
  linarith

-- REPORTS
end SK
end
end
#check SK.expo_shift_lower
#print axioms SK.expo_shift_lower
#check SK.single_support
#print axioms SK.single_support
#check SK.ring_comparison
#print axioms SK.ring_comparison
