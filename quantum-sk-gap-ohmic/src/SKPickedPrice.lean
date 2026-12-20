module
public import SKFinitePowers

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem picked_average (I : Fin n → Fin m) (g : TensorSample n k) (β : ℝ) (p : History m) :
    tensorForm (fun _ i => timeMean β (I i) p) g =
    ∫ t : Fin k → ℝ, cornerVal (fun j i => spinPath p (β*t j) (I i)) g ∂Measure.pi (fun _ => clock) := by
  let μ : Measure (Fin k → ℝ) := Measure.pi fun _ => clock
  have : IsProbabilityMeasure μ := by unfold μ;infer_instance
  let f := fun (u : TensorIndex n k) (j : Fin k) (t : ℝ) => spin p (I (u j)) (β*t) / Real.sqrt n
  have i (u : TensorIndex n k) : Integrable (fun t : Fin k → ℝ => ∏ j, f u j (t j)) μ := by
    have m (j : Fin k) : Measurable (fun t : Fin k → ℝ => f u j (t j)) :=
      ((spin_joint m (I (u j))).comp (measurable_const.prodMk
        (measurable_const.mul (measurable_pi_apply j)))).div_const _
    refine tame_int ⟨Finset.measurable_fun_prod _ (fun j _ => m j), (1 / Real.sqrt n)^k,fun t => ?_⟩
    simp [abs_prod,f,abs_div,abs_spin,abs_of_nonneg (Real.sqrt_nonneg _)]
  change (∑ u, (∏ j, timeMean β (I (u j)) p / Real.sqrt n) * g u) =
    ∫ t, ∑ u, (∏ j, f u j (t j)) * g u ∂μ
  rw [integral_finsetSum _ (fun u _ => (i u).mul_const _)]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_mul_const,integral_fintype_prod_eq_prod (f u)]
  simp only [timeMean,f,integral_div]

theorem picked_price (I : Fin n → Fin m) (hn : 0 < n) (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (g : PowerDraw n) (β : ℝ) (p : History m) (k : ℕ) :
    ‖pickedTerm I β a g p k‖ ≤ ((1/2:ℝ)^k*(k+3)+randomBill k g)*Real.sqrt n := by
  have e : |tensorForm (fun _ i => timeMean β (I i) p) (g k)| ≤
      (((k+1:ℕ):ℝ)+2+tensorBill (g k))*Real.sqrt n := by
    rw [picked_average,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C:=(((k+1:ℕ):ℝ)+2+tensorBill (g k))*Real.sqrt n) ?_).trans_eq (by simp)
    exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs];exact paid_corner hn (g k) _
  rw [pickedTerm,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(k+1)),
    abs_of_nonneg (zero_le_one.trans (ha k).1)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (ha k).2 (by positivity))
    e (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold randomBill
  push_cast
  ring

theorem picked_cap (I : Fin n → Fin m) (hn : 0 < n) (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (g : PowerDraw n) (r : Summable (fun k => randomBill k g)) (β γ : ℝ) (p : History m) :
    Summable (fun k => ‖pickedTerm I β a g p k‖) ∧
    |pickedSum I β γ a g p| ≤ (n:ℝ)^(γ+1/2)*(8+extraBill g) := by
  have t := (base_price.add r.hasSum).mul_right (Real.sqrt n)
  have u := t.summable.of_nonneg_of_le (fun k => norm_nonneg _) (picked_price I hn a ha g β p)
  refine ⟨u,?_⟩
  have l := u.of_norm.hasSum.norm_le_of_bounded t (picked_price I hn a ha g β p)
  rw [Real.norm_eq_abs] at l
  rw [pickedSum,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^γ),
    Real.rpow_add (by positivity),← Real.sqrt_eq_rpow,mul_assoc,mul_comm (Real.sqrt n)]
  exact mul_le_mul_of_nonneg_left l (by positivity)


-- REPORTS
end SK
end
end
#check SK.picked_average
#print axioms SK.picked_average
#check SK.picked_price
#print axioms SK.picked_price
#check SK.picked_cap
#print axioms SK.picked_cap
