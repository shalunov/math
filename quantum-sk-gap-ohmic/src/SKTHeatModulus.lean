module
public import SKTCombine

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


def unitSlope (F : ℝ → ℝ) := ∀ x y, F x ≤ F y + |x-y|

theorem terminal_unit (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) :
    unitSlope (terminalLog Γ β X q) := by
  rw [printed_terminal_eq]
  intro x y
  have j : |printedScalarTerminal Γ β X q x - printedScalarTerminal Γ β X q y| ≤ 1 * |x-y| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ) (f:=printedScalarTerminal Γ β X q)
        (fun t _ => (scalar_terminal_actual_mean hg hb X q t).differentiableAt)
        (fun t _ => by rw [Real.norm_eq_abs,(scalar_terminal_actual_mean hg hb X q t).deriv]
                       exact (printed_terminal_mean_strict hg hb X q t).le)
        convex_univ (Set.mem_univ y) (Set.mem_univ x)
  linarith [(le_abs_self _).trans j]

theorem heat_unit (h : controlledLog C F) (j : unitSlope F) (a : 0 ≤ d) (s : ℝ) :
    unitSlope (massStep d s F) := by
  intro x y
  apply step_shift_order h h a le_rfl
  intro z
  simpa only [add_sub_add_right_eq_sub] using j (x+s*z) (y+s*z)

theorem tower_unit (h : controlledLog C F) (j : unitSlope F)
    (a : ∀ i, 0 ≤ w i) (r : ℕ → ℝ) (l : ℕ) :
    unitSlope (heatTower w r l F) := by
  induction l generalizing F C with
  | zero => exact j
  | succ l ih => exact ih (heat_step_bound h (r l) (a l)) (heat_unit h j (a l) _)

def heatModulus (s : ℝ) := massStep 1 s (fun x => |x|) 0

theorem abs_control : controlledLog 0 (fun x => |x|) :=
  ⟨(continuous_abs : Continuous (abs : ℝ → ℝ)).measurable,by simp⟩

theorem heat_last_bound (h : controlledLog C F) (j : unitSlope F)
    (a : 0 ≤ d) (u : d ≤ 1) (x s : ℝ) :
    massStep d s F x ≤ F x + heatModulus s := by
  rw [add_comm]
  apply step_shift_order h abs_control a u
  intro z
  have v := j (x+s*z) x
  rw [add_sub_cancel_left] at v
  simpa only [zero_add,add_comm (F x)] using v

theorem heat_first_bound (h : controlledLog C F) (j : unitSlope F)
    (x s : ℝ) : F x ≤ massStep 0 s F x + heatModulus s := by
  have e := step_order (s:=s) (x:=0) (y:=0) abs_control abs_control
    (p:=0) le_rfl zero_le_one (fun _ => le_rfl)
  apply le_trans _ (add_le_add le_rfl e)
  rw [step_mean h,step_mean abs_control,← integral_add (light_int (heat_light_one h _ _))
    (light_int (heat_light_one abs_control _ _))]
  have k := (light_int (heat_light_one h s x)).add (light_int (heat_light_one abs_control s 0))
  have a := integral_mono (integrable_const (F x)) k (fun z => by
    simp only [Pi.add_apply,zero_add]
    simpa only [sub_add_cancel_left, abs_neg] using j x (x+s*z))
  rw [integral_const,probReal_univ,one_smul] at a
  exact a

-- REPORTS
end SK
end
end
#check SK.terminal_unit
#print axioms SK.terminal_unit
#check SK.heat_unit
#print axioms SK.heat_unit
#check SK.tower_unit
#print axioms SK.tower_unit
#check SK.abs_control
#print axioms SK.abs_control
#check SK.heat_last_bound
#print axioms SK.heat_last_bound
#check SK.heat_first_bound
#print axioms SK.heat_first_bound
