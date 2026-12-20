module
public import SKFPrefix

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


def bend (F : ℝ → ℝ) (L : ℝ) := ∀ x y, F x ≤ F y + L*|x-y|
variable {L : ℝ}

theorem one_bend (h : unitSlope F) : bend F 1 := by simpa [bend,unitSlope] using h

theorem bend_tower (h : controlledLog C F) (j : bend F L) (p : ∀ i, 0 ≤ w i)
    (r : ℕ → ℝ) (n : ℕ) : bend (heatTower w r n F) L := by
  induction n generalizing C F with
  | zero => exact j
  | succ n ih =>
    apply ih (heat_step_bound h (r n) (p n))
    intro x y
    apply step_shift_order h h (p n) le_rfl
    intro z
    simpa only [add_sub_add_right_eq_sub] using j (x+r n*z) (y+r n*z)

theorem bend_last (h : controlledLog C F) (j : bend F L) (a : 0 ≤ d) (b : d ≤ 1)
    (s x : ℝ) : massStep d s F x ≤ F x + heatModulus (L*s) := by
  apply (step_order (x:=x) (y:=x) h h a b (s:=s) (fun _ => le_rfl)).trans
  rw [heatModulus,←Real.exp_le_exp,Real.exp_add]
  have g := step_mgf h s x (show (1:ℝ) ≠ 0 from one_ne_zero)
  have k := step_mgf abs_control (L*s) 0 (show (1:ℝ) ≠ 0 from one_ne_zero)
  rw [one_mul] at g k
  rw [g,k,←integral_const_mul]
  apply integral_mono ((heat_light_one h s x).2 1)
    (((heat_light_one abs_control (L*s) 0).2 1).const_mul _)
  intro y
  dsimp only
  rw [←Real.exp_add,Real.exp_le_exp,one_mul,one_mul,zero_add,mul_assoc L,abs_mul L]
  simpa only [add_sub_cancel_left] using (j (x+s*y) x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))

theorem bend_first (h : controlledLog C F) (j : bend F L) (s x : ℝ) :
    F x ≤ massStep 0 s F x + heatModulus (L*s) := by
  have e := step_order (s:=L*s) (x:=0) (y:=0) abs_control abs_control
    (p:=0) le_rfl zero_le_one (fun _ => le_rfl)
  apply le_trans _ (add_le_add le_rfl e)
  rw [step_mean h,step_mean abs_control,←integral_add (light_int (heat_light_one h _ _))
    (light_int (heat_light_one abs_control _ _))]
  have k := (light_int (heat_light_one h s x)).add (light_int (heat_light_one abs_control (L*s) 0))
  have a := integral_mono (integrable_const (F x)) k (fun z => by
    simp only [Pi.add_apply,zero_add,mul_assoc L,abs_mul L]
    simpa only [sub_add_cancel_left,abs_neg] using (j x (x+s*z)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))))
  rw [integral_const,probReal_univ,one_smul] at a
  exact a

theorem bend_steps (h : controlledLog C F) (j : bend F L)
    (p : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (e : t^2 = (n:ℝ)*s^2) (x : ℝ) :
    |heatTower w (fun _ => s) n F x - F x| ≤ heatModulus (L*t) := by
  have u := tower_le (w:=w) (v:=fun _ => 1) h h (fun i => (p i).1) (fun i => (p i).2)
    (fun _ => s) n (E:=0) (fun _ => le_rfl.trans_eq (add_zero _).symm) x
  have v := tower_le (w:=fun _ => 0) (v:=w) h h (fun _ => le_rfl) (fun i => (p i).1)
    (fun _ => s) n (E:=0) (fun _ => le_rfl.trans_eq (add_zero _).symm) x
  rw [block_whole h zero_le_one _ (fun _ _ => rfl) e,add_zero] at u
  rw [block_whole h (d:=0) le_rfl _ (fun _ _ => rfl) e,add_zero] at v
  rw [abs_le]
  constructor <;> linarith [bend_last h j zero_le_one le_rfl t x,bend_first h j t x]
theorem modulus_le {s t : ℝ} (v : |s| ≤ |t|) : heatModulus s ≤ heatModulus t := by
  unfold heatModulus
  rw [←Real.exp_le_exp]
  have j (a) : Real.exp (massStep 1 a (fun x => |x|) 0) =
      ∫ y, Real.exp (1*|0+a*y|) ∂gaussianReal 0 1 := by
    simpa using step_mgf abs_control a 0 (d:=1) one_ne_zero
  rw [j,j]
  apply integral_mono ((heat_light_one abs_control s 0).2 1) ((heat_light_one abs_control t 0).2 1)
  intro y
  simp only [one_mul,zero_add,Real.exp_le_exp,abs_mul]
  exact mul_le_mul_of_nonneg_right v (abs_nonneg _)

theorem modulus_null {r : ℕ → ℝ} (e : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => heatModulus (r n)) atTop (𝓝 0) := by
  obtain ⟨B,b⟩ := e.abs.bddAbove_range
  have b (n) : |r n| ≤ B := b ⟨n,rfl⟩
  have h {v : ℝ} (a : |v| ≤ B) :
      belowMark (fun z => 0+B * |z|) (gaussianMark (fun x => |x|) v) := by
    have j := heat_control abs_control v
    exact ⟨j.1,fun y p => (j.2 y p).trans (by dsimp; gcongr)⟩
  have a := branch_limit (private_major 0 B) (h (v:=0) (by simpa using (abs_nonneg (r 0)).trans (b 0)))
    (fun k => h (b k)) (fun y p =>
      (show Tendsto (fun k => |y+r k*p|) atTop (𝓝 |y+0*p|) from
        ((e.mul_const p).const_add y).abs)) 1 0
  simp_rw [gaussian_branch abs_control.1,step_zero,abs_zero] at a
  exact a

-- REPORTS
end SK
end
end
#check SK.one_bend
#print axioms SK.one_bend
#check SK.bend_tower
#print axioms SK.bend_tower
#check SK.bend_last
#print axioms SK.bend_last
#check SK.bend_first
#print axioms SK.bend_first
#check SK.bend_steps
#print axioms SK.bend_steps
#check SK.modulus_le
#print axioms SK.modulus_le
#check SK.modulus_null
#print axioms SK.modulus_null
