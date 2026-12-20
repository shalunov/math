module
public import SKResidence

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
abbrev Plan (n : ℕ) := List (ℝ × (Cube n → ℂ))

noncomputable def ordered (β : ℝ) (s : ℝ) : Plan n → Prop
  | [] => s ≤ β
  | (t,_)::m => s ≤ t ∧ ordered β t m

noncomputable def observe (f : ℝ → Cube n) : Plan n → ℂ
  | [] => 1
  | (t,a)::m => a (f t) * observe f m

noncomputable def trajectory (x : Cube n) (k : ℕ) (w : Tape n k) := fun t => pathAt t x k w

noncomputable def ray (d : Cube n → ℝ) (Γ β s : ℝ) (x y : Cube n) (m : Plan n)
    (k : ℕ) (w : Tape n k) : ℂ :=
  (dyWeight d Γ β s x k w : ℂ) *
    (if finish x k w = y then observe (trajectory x k w) m else 0)

noncomputable def layer (d : Cube n → ℝ) (Γ β s : ℝ) (x y : Cube n) (m : Plan n) (k : ℕ) :=
  ∫ w, ray d Γ β s x y m k w ∂baseTape n β k

noncomputable def truncDy (d : Cube n → ℝ) (Γ β s : ℝ) (x y : Cube n) (m : Plan n) (k : ℕ) :=
  ∑ b ∈ range k, layer d Γ β s x y m b

noncomputable def sizeD (d : Cube n → ℝ) := ∑ x, |d x|

variable {d : Cube n → ℝ} {β s t Γ : ℝ} {m : Plan n}

theorem ordered_end (h : ordered β s m) : s ≤ β := by
  induction m generalizing s with
  | nil => exact h
  | cons a m ih => exact le_trans h.1 (ih h.2)

theorem ordered_after (h : ordered β s m) {a : ℝ × (Cube n → ℂ)} (ha : a ∈ m) :
    s ≤ a.1 := by
  induction m generalizing s with
  | nil => simp at ha
  | cons b m ih =>
    rcases List.mem_cons.mp ha with e|e
    · subst b;exact h.1
    · exact h.1.trans (ih h.2 e)

theorem observe_eq {f g : ℝ → Cube n}
    (h : ∀ a ∈ m, f a.1 = g a.1) : observe f m = observe g m := by
  induction m with
  | nil => rfl
  | cons a m ih =>
    rw [observe,observe,h a (List.mem_cons_self ..),ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem stay_upper (x : Cube n) (h : s ≤ t) : stay d s t x ≤ Real.exp (sizeD d * (t-s)) := by
  apply Real.exp_le_exp.mpr
  rw [show (s-t)*d x = -d x * (t-s) by ring]
  exact mul_le_mul_of_nonneg_right ((neg_le_abs _).trans
    (single_le_sum (f := fun z => |d z|) (fun _ _ => abs_nonneg _) (mem_univ x))) (sub_nonneg.mpr h)

theorem dy_upper (d : Cube n → ℝ) (Γ : ℝ) (x : Cube n) (h : s ≤ β)
    (k : ℕ) (w : Tape n k) : |dyWeight d Γ β s x k w| ≤
      Real.exp (sizeD d * (β-s)) * |Γ|^k := by
  induction k generalizing x s with
  | zero =>
    rw [dyWeight,abs_of_pos (show 0 < stay d s β x from Real.exp_pos _),pow_zero,mul_one]
    exact stay_upper x h
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    simp only [dyWeight]
    split
    · next a =>
      rw [abs_mul,abs_mul,abs_of_pos (show 0 < stay d s w.2.1 x from Real.exp_pos _)]
      refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (stay_upper x a.1.le)
        (abs_nonneg Γ)) (ih _ a.2.le _) (abs_nonneg _) (by positivity)) ?_
      rw [show sizeD d * (β-s) = sizeD d * (w.2.1-s)+sizeD d * (β-w.2.1) by ring,
        Real.exp_add,pow_succ]
      exact le_of_eq (by ring)
    · rw [abs_zero]; positivity

theorem obs_bound (m : Plan n) : ∃ B : ℝ, 0 ≤ B ∧ ∀ f, ‖observe f m‖ ≤ B := by
  induction m with
  | nil => exact ⟨1,zero_le_one,by simp [observe]⟩
  | cons a m ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨(∑ x, ‖a.2 x‖)*B, by positivity, fun f => ?_⟩
    rw [observe,norm_mul]
    exact mul_le_mul (single_le_sum (f := fun x => ‖a.2 x‖)
      (fun _ _ => norm_nonneg _) (mem_univ _)) (h f) (norm_nonneg _) (by positivity)

theorem obs_meas (m : Plan n) : Measurable (fun f => observe f m) := by
  induction m with
  | nil => exact measurable_const
  | cons a m ih => exact ((measurable_of_finite a.2).comp (measurable_pi_apply a.1)).mul ih

theorem traj_meas (x : Cube n) (k : ℕ) : Measurable (trajectory x k) :=
  measurable_pi_lambda _ fun t => path_meas t x k

theorem ray_meas (d : Cube n → ℝ) (Γ β s : ℝ) (x y : Cube n) (m : Plan n) (k : ℕ) :
    Measurable (ray d Γ β s x y m k) := by
  exact (Complex.continuous_ofReal.measurable.comp (density_meas d Γ β x k (r := fun _ : Tape n k => s) (z := id)
    measurable_const measurable_id)).mul (Measurable.ite
    (measurableSet_eq_fun (jump_meas x k) measurable_const)
    ((obs_meas m).comp (traj_meas x k)) measurable_const)

theorem ray_int (d : Cube n → ℝ) (Γ : ℝ) (h : s ≤ β) (x y : Cube n) (m : Plan n) (k : ℕ)
    {A : Type} [MeasurableSpace A] {μ : Measure A} [IsFiniteMeasure μ]
    {z : A → Tape n k} (hz : Measurable z) :
    Integrable (fun a => ray d Γ β s x y m k (z a)) μ := by
  obtain ⟨B,hB,hf⟩ := obs_bound m
  refine (integrable_const (Real.exp (sizeD d * (β-s)) * |Γ|^k * B)).mono'
    ((ray_meas d Γ β s x y m k).comp hz).aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [ray,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul (dy_upper d Γ x h k _) _ (norm_nonneg _) (by positivity)
  split
  · exact hf _
  · simpa using hB

-- REPORTS
end SK
end
end
#check SK.ordered_end
#print axioms SK.ordered_end
#check SK.ordered_after
#print axioms SK.ordered_after
#check SK.observe_eq
#print axioms SK.observe_eq
#check SK.stay_upper
#print axioms SK.stay_upper
#check SK.dy_upper
#print axioms SK.dy_upper
#check SK.obs_bound
#print axioms SK.obs_bound
#check SK.obs_meas
#print axioms SK.obs_meas
#check SK.traj_meas
#print axioms SK.traj_meas
#check SK.ray_meas
#print axioms SK.ray_meas
#check SK.ray_int
#print axioms SK.ray_int
