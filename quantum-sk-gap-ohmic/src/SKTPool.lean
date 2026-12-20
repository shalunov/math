module
public import SKTLight

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def logPool (x : I → ℝ) := Real.log (∑ i, Real.exp (x i))

theorem pool_pos [Nonempty I] (x : I → ℝ) : 0 < ∑ i, Real.exp (x i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem pool_one (x : I → ℝ) (i : I) : x i ≤ logPool x := by
  have : Nonempty I := ⟨i⟩
  exact (Real.le_log_iff_exp_le (pool_pos x)).mpr
    (Finset.single_le_sum (f:=fun j => Real.exp (x j)) (fun _ _ => (Real.exp_pos _).le) (mem_univ _))

theorem pool_size [Nonempty I] (x : I → ℝ) :
    |logPool x| ≤ |(∑ i, |x i|)| + Real.log (Fintype.card I) := by
  have a (i) := Finset.single_le_sum (f:=fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have h : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=I)
  rw [abs_of_nonneg (show 0 ≤ ∑ i, |x i| from Finset.sum_nonneg (fun _ _ => abs_nonneg _)),abs_le]
  constructor
  · obtain ⟨i⟩ := ‹Nonempty I›
    linarith [pool_one x i,neg_le_abs (x i),a i, Real.log_nonneg h]
  rw [logPool,Real.log_le_iff_le_exp (pool_pos x),Real.exp_add,Real.exp_log (by linarith),mul_comm]
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => Real.exp (x i))
    (Real.exp (∑ i, |x i|)) (fun i _ => Real.exp_le_exp.mpr ((le_abs_self _).trans (a i)))

theorem light_pool [Nonempty I] {F : I → P → ℝ} (h : ∀ i, lightLog μ (F i)) :
    lightLog μ (fun x => logPool (fun i => F i x)) := by
  have e (i : I) : lightLog μ (fun x => |F i x|) :=
    light_dom (B:=0) (h i) (h i).1.abs (fun _ => by simp)
  refine light_dom (light_sum e) ?_ (fun x => pool_size (fun i => F i x))
  exact (Finset.measurable_fun_sum _ fun i _ => (h i).1.exp).log

theorem pool_shift [Nonempty I] (x : I → ℝ) (C : ℝ) :
    logPool (fun i => C + x i) = C + logPool x := by
  simp only [logPool,Real.exp_add,← Finset.mul_sum,Real.log_mul (Real.exp_pos _).ne'
    (pool_pos x).ne',Real.log_exp]

theorem pool_flatten [Nonempty I] [Nonempty J] (x : I → J → ℝ) :
    logPool (fun i => logPool (x i)) = logPool (fun z : I × J => x z.1 z.2) := by
  simp only [logPool,Real.exp_log (pool_pos _),Fintype.sum_prod_type]

theorem pool_frac [Nonempty I] (x : I → ℝ) (p : 0 < d) (u : d ≤ 1) :
    Real.exp (d * logPool x) ≤ ∑ i, Real.exp (d*x i) := by
  have e (T : Finset I) : (∑ i ∈ T, Real.exp (x i)) ^ d ≤ ∑ i ∈ T, Real.exp (d*x i) := by
    induction T using Finset.induction_on with
    | empty => simp [Real.zero_rpow p.ne']
    | @insert i T a ih =>
      rw [Finset.sum_insert a,Finset.sum_insert a]
      refine (Real.rpow_add_le_add_rpow (Real.exp_pos _).le
        (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) p.le u).trans (add_le_add ?_ ih)
      rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]
  rw [logPool,mul_comm,← Real.rpow_def_of_pos (pool_pos _)]
  exact e _

-- REPORTS
end SK
end
end
#check SK.pool_pos
#print axioms SK.pool_pos
#check SK.pool_one
#print axioms SK.pool_one
#check SK.pool_size
#print axioms SK.pool_size
#check SK.light_pool
#print axioms SK.light_pool
#check SK.pool_shift
#print axioms SK.pool_shift
#check SK.pool_flatten
#print axioms SK.pool_flatten
#check SK.pool_frac
#print axioms SK.pool_frac
