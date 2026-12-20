module
public import SKMLogClip

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}
variable {H : P → ℝ} {J : ℝ → P → ℝ} {Y : ℕ → ℝ → P → ℝ} {b : ℝ}

def cumWind (r : ℕ → ℝ) (g : Fin l → ℝ) := ∑ j : Fin l, r j * g j
def oneBill (r : ℕ → ℝ) (H : P → ℝ) (z : (Fin l → ℝ) × P) :=
  Real.exp (4 * |cumWind r z.1|)*Real.exp (4*H z.2)
def batchBill (l : ℕ) (r : ℕ → ℝ) (μ : Measure P) (H : P → ℝ) :=
  ∫ z, oneBill r H z ∂(white (Fin l)).prod μ
def billAt (c : Pattern m l) (r : ℕ → ℝ) (H : P → ℝ) (i : Fin m) (z : Batch P m l) :=
  Real.exp (4 * |field r z.1 (c i)|)*Real.exp (4*H (z.2 i))
def billMean (c : Pattern m l) (r : ℕ → ℝ) (H : P → ℝ) (z : Batch P m l) :=
  ∫ i, billAt c r H i z ∂flat m

theorem cum_wind_exp (l : ℕ) (r : ℕ → ℝ) (t : ℝ) :
    Integrable (fun g => Real.exp (t*cumWind r g)) (white (Fin l)) := by
  by_contra h
  have w := white_laplace (fun j : Fin l => t*r j) 0
  simp only [add_zero,mul_assoc,← Finset.mul_sum] at w
  exact (Real.exp_pos _).ne' (w.symm.trans (integral_undef h))

omit [IsProbabilityMeasure μ] in
theorem single_bill_int (a : majorMark μ H) (l : ℕ) (r : ℕ → ℝ) :
    Integrable (oneBill r H) ((white (Fin l)).prod μ) := by
  have t : Integrable (fun g => Real.exp (4 * |cumWind r g|)) (white (Fin l)) := by
    refine ((cum_wind_exp l r 4).add (cum_wind_exp l r (-4))).mono'
      (by apply Measurable.aestronglyMeasurable;unfold cumWind;fun_prop) (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply]
    rcases le_total 0 (cumWind r g) with h|h
    · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  exact t.mul_prod (a.2.2 4)

theorem bill_vertex (a : majorMark μ H) (c : Pattern m l) (r : ℕ → ℝ) (i : Fin m) :
    Integrable (billAt c r H i) (batchLaw μ m l) ∧
    (∫ z, billAt c r H i z ∂batchLaw μ m l) = batchBill l r μ H := by
  let e := fun j : Fin l => (j,c i j.castSucc)
  have u : Function.Injective e := fun _ _ t => congrArg Prod.fst t
  have p := (white_crop u).prod (measurePreserving_eval (fun _ : Fin m => μ) i)
  have v : Measurable (oneBill (l:=l) r H) := by
    have := a.1
    unfold oneBill cumWind
    fun_prop
  exact ⟨p.integrable_comp_of_integrable (single_bill_int a l r),sampled_integral p v⟩

theorem mean_bill [NeZero m] (a : majorMark μ H) (c : Pattern m l) (r : ℕ → ℝ) :
    Integrable (billMean c r H) (batchLaw μ m l) ∧
    (∫ z, billMean c r H z ∂batchLaw μ m l) = batchBill l r μ H := by
  unfold billMean
  simp_rw [flat_integral]
  refine ⟨(integrable_finsetSum _ (fun i _ => (bill_vertex a c r i).1)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun i _ => (bill_vertex a c r i).1)]
  simp only [(bill_vertex a c r _).2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne m)

theorem bill_point [NeZero m] (h : belowMark H F) (c : Pattern m l) (r : ℕ → ℝ) (z : Batch P m l) :
    expoBudget (fun i => Function.uncurry F (observation c r i z)) ≤ billMean c r H z := by
  apply integral_mono (tame_int (finite_tame _)) (tame_int (finite_tame _))
  intro i
  dsimp only [billAt]
  rw [← Real.exp_add,Real.exp_le_exp,← mul_add]
  exact mul_le_mul_of_nonneg_left (h.2 _ _) (by norm_num)

-- REPORTS
end SK
end
end
#check SK.cum_wind_exp
#print axioms SK.cum_wind_exp
#check SK.single_bill_int
#print axioms SK.single_bill_int
#check SK.bill_vertex
#print axioms SK.bill_vertex
#check SK.mean_bill
#print axioms SK.mean_bill
#check SK.bill_point
#print axioms SK.bill_point
