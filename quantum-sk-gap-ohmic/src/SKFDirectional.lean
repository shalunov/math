module
public import SKFReprice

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


def testedSite (Γ β : ℝ) (X J : Kern) (q y : ℝ) :=
  expoE (freeLoops 1 Γ β) (spinExp β X q y) (localMark β J)

theorem tested_cont (hg : 0 ≤ Γ) (hb : 0 < β) (X J : Kern) (q : ℝ) :
    Continuous (testedSite Γ β X J q) := by
  have := free_prob hg hb 1
  have h : LocalCap (spinExp β X q) := by
    rw [show spinExp β X q = fun y p => spinExp β X q 0 p + y * timeMean β 0 p by
      funext y p;unfold spinExp;ring]
    exact window_add (fixed_window (spin_bounded ..))
      (window_mul (scalar_window continuous_id) (fixed_window (mean_tame ..)))
  apply continuous_iff_continuousAt.mpr
  intro y
  refine (avg_diff (μ:=freeLoops 1 Γ β) h (fixed_window (mean_tame β 0)) ?_ y
    (local_tilt_tame β J 1)).continuousAt
  intro x p
  unfold spinExp
  simpa only [one_mul] using ((((hasDerivAt_id' x).mul_const (timeMean β 0 p)).add_const
    (inner ℝ X (Qblock β p))).sub_const (β^2*q/2 * timeMean β 0 p^2))

theorem tested_bound (hg : 0 ≤ Γ) (hb : 0 < β) (X J : Kern) (q y : ℝ) :
    |testedSite Γ β X J q y| ≤ ‖J‖ := by
  have := free_prob hg hb 1
  exact expo_bound (spin_bounded ..) (local_tilt_tame β J 1) (single_mark_le β J)

theorem terminal_direction (hg : 0 ≤ Γ) (hb : 0 < β) (X J : Kern) (q y t : ℝ) :
    HasDerivAt (fun u => terminalLog Γ β (X + u • J) q y)
      (testedSite Γ β (X + t • J) J q y) t := by
  have := free_prob hg hb 1
  have h : LocalCap (fun u => spinExp β (X+u • J) q y) := by
    rw [show (fun u : ℝ => spinExp β (X+u • J) q y) =
      fun u p => spinExp β X q y p + u * localMark β J p by
      funext u p
      simp only [spinExp,localMark,Nat.cast_one,inner_add_left,real_inner_smul_left]
      ring]
    exact window_add (fixed_window (spin_bounded ..))
      (window_mul (scalar_window continuous_id) (fixed_window (local_tilt_tame ..)))
  refine log_expo_diff h (fixed_window (local_tilt_tame β J 1)) ?_ t
  intro x p
  simp only [spinExp,localMark,Nat.cast_one,one_mul,inner_add_left,real_inner_smul_left]
  simpa only [one_mul] using ((((hasDerivAt_id' x).mul_const (inner ℝ J (Qblock β p))).const_add
    (inner ℝ X (Qblock β p))).const_add (y*timeMean β 0 p)).sub_const (β^2*q/2 * timeMean β 0 p^2)

theorem averaged_direction (hg : 0 ≤ Γ) (hb : 0 < β) (X J : Kern) (q : ℝ)
    (ν : ProbabilityMeasure ℝ) :
    HasDerivAt (fun u : ℝ => ∫ y, Real.exp
      (terminalLog Γ β (X + u • J) q y - terminalLog Γ β X q y) ∂ν.toMeasure)
      (∫ y, testedSite Γ β X J q y ∂ν.toMeasure) 0 := by
  let A := fun (u y : ℝ) => terminalLog Γ β (X + u • J) q y - terminalLog Γ β X q y
  let B := fun (u : ℝ) => testedSite Γ β (X + u • J) J q
  have a : LocalCap A := by
    intro t
    have c (Z : Kern) := smooth_continuous (heat_square (terminal_smooth hg hb Z q))
    refine ⟨((c _).sub (c _)).measurable,‖X + t • J - X‖+1,?_⟩
    have v : Continuous (fun u : ℝ => ‖X+u • J-X‖) := by fun_prop
    filter_upwards [v.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖X + t • J - X‖))] with u hu y
    exact (terminal_diff_bound hg hb X _ q y).trans hu.le
  have b : LocalCap B := fun t => ⟨(tested_cont hg hb _ _ _).measurable,‖J‖,
    Eventually.of_forall fun _ => tested_bound hg hb _ _ _⟩
  have m (t y) : HasDerivAt (fun u => A u y) (B t y) t :=
    (terminal_direction hg hb X J q y t).sub_const _
  have j := window_diff (μ:=ν.toMeasure) (window_exp a) (window_mul (window_exp a) b)
    (fun t y => (m t y).exp) 0
  simpa only [A,B,zero_smul,add_zero,sub_self,Real.exp_zero,one_mul] using j
-- REPORTS
end SK
end
end
#check SK.tested_cont
#print axioms SK.tested_cont
#check SK.tested_bound
#print axioms SK.tested_bound
#check SK.terminal_direction
#print axioms SK.terminal_direction
#check SK.averaged_direction
#print axioms SK.averaged_direction
