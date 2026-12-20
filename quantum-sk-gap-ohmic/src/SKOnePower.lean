module
public import SKPowerRefresh

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def powerScale (n k : ℕ) (γ : ℝ) := (n:ℝ)^γ * (1/2:ℝ)^(k+1)

def powerFeature (β : ℝ) (i : TensorIndex n k) (p : History n) :=
  multiCoeff (fun _ j => timeMean β j p) i

theorem feature_tame (β : ℝ) (i : TensorIndex n k) : Tame (powerFeature β i) := by
  refine ⟨Finset.measurable_fun_prod Finset.univ (fun (j : Fin k) _ => (mean_tame β (i j)).1.div_const (Real.sqrt n)),
    ∏ _ : Fin k, (1:ℝ)/Real.sqrt n, fun p => ?_⟩
  simp only [powerFeature,multiCoeff,abs_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro j _
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg n)]
  exact div_le_div_of_nonneg_right (mean_abs ..) (Real.sqrt_nonneg _)

theorem source_tame (β : ℝ) (z : TensorSample n k) : Tame (tensorSource β z) :=
  tame_sum (F:=fun i p => powerFeature β i p * z i)
    fun i => tame_mul (feature_tame β i) (tame_const _)

def erasePower (β γ : ℝ) (a : ℕ → ℝ) (z : PowerDraw n) (k : ℕ) (p : History n) :=
  commonTilt β γ a z p - powerScale n k γ * a k * tensorSource β (z k) p

theorem erase_tame (hn : 0 < n) (β γ : ℝ) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2)
    {z : PowerDraw n} (r : Summable (fun j => randomBill j z)) (k : ℕ) :
    Tame (erasePower β γ a z k) :=
  tame_sub (f:=commonTilt β γ a z) ⟨common_meas _ _ _ _,_,fun p => (common_price hn a ha z r β γ p).2⟩
    (tame_mul (tame_const _) (source_tame _ _))

theorem replace_coordinate (hn : 0 < n) (β γ : ℝ) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2)
    {z : PowerDraw n} (r : Summable (fun j => randomBill j z)) (k : ℕ)
    (t : ℝ) (g : TensorSample n (k+1)) :
    commonTilt β γ (Function.update a k t) (refreshPower k (z,g)) =
      fun p => erasePower β γ a z k p + powerScale n k γ * t * tensorSource β g p := by
  funext p
  have u := (common_price hn a ha z r β γ p).1.of_norm.hasSum
  let J := (1/2:ℝ)^(k+1) * t * tensorSource β g p
  have b : commonTerm β (Function.update a k t) (refreshPower k (z,g)) p =
      Function.update (commonTerm β a z p) k J := by
    ext i
    by_cases h : i = k
    · subst i; simp [commonTerm,refreshPower,J]
    simp [commonTerm,refreshPower,h]
  rw [commonTilt,b,(u.update k J).tsum_eq]
  unfold erasePower powerScale commonTilt J
  simp only [commonTerm]
  ring

theorem refresh_score (hn : 0 < n) (β γ : ℝ) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2)
    {z : PowerDraw n} (r : Summable (fun j => randomBill j z)) (k : ℕ)
    (t : ℝ) (g : TensorSample n (k+1)) :
    commonTilt β γ (Function.update a k t) (refreshPower k (z,g)) =
      gScore (erasePower β γ a z k) (powerFeature β) (fun _ => powerScale n k γ * t) 0 g := by
  rw [replace_coordinate hn β γ ha r]
  funext p
  simp only [gScore,Pi.zero_apply,zero_mul,add_zero,tensorSource,tensorForm,Finset.mul_sum,powerFeature]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by ring)

-- REPORTS
end SK
end
end
#check SK.feature_tame
#print axioms SK.feature_tame
#check SK.source_tame
#print axioms SK.source_tame
#check SK.erase_tame
#print axioms SK.erase_tame
#check SK.replace_coordinate
#print axioms SK.replace_coordinate
#check SK.refresh_score
#print axioms SK.refresh_score
