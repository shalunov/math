module
public import SKJointIdentification

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

def flat (m : ℕ) : Measure (Fin m) := (m:ℝ≥0∞)⁻¹ • Measure.count

instance flatProb (m : ℕ) [NeZero m] : IsProbabilityMeasure (flat m) := by
  constructor
  rw [flat,Measure.smul_apply,smul_eq_mul,Measure.count_univ,ENat.card_eq_coe_fintype_card,
    Fintype.card_fin,ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne m) (by finiteness)

theorem flat_integral (f : Fin m → ℝ) :
    (∫ i, f i ∂flat m) = (∑ i, f i)/m := by
  rw [flat,integral_smul_measure,integral_count,smul_eq_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,div_eq_mul_inv,mul_comm]

theorem finite_tame (f : Fin m → ℝ) : Tame f :=
  ⟨measurable_of_finite _,∑ i, |f i|,fun i => Finset.single_le_sum
    (f:=fun i => |f i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)⟩

theorem iid_pair (μ : Measure P) [IsProbabilityMeasure μ] {i j : Fin m} (h : i ≠ j) :
    MeasurePreserving (fun x : Fin m → P => (x i,x j)) (iidPaths μ m) (μ.prod μ) := by
  have f : Function.Injective (![i,j] : Fin 2 → Fin m) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [h,Ne.symm h]
  exact (measurePreserving_finTwoArrow μ).comp (sample_coords μ f)

theorem centered_column {f : P → ℝ} (u : Tame f) (z : ∫ p, f p ∂μ = 0) :
    (∫ x, (∑ i, f (x i))^2 ∂iidPaths μ m) = m * (∫ p, f p ^ 2 ∂μ) := by
  let A := fun (i j : Fin m) (x : Fin m → P) => f (x i)*f (x j)
  have k (i j : Fin m) : Integrable (A i j) (iidPaths μ m) :=
    tame_int (tame_mul (pair_tame u (measurable_pi_apply i)) (pair_tame u (measurable_pi_apply j)))
  have b (i j : Fin m) : (∫ x, A i j x ∂iidPaths μ m) =
      if i = j then (∫ p, f p ^ 2 ∂μ) else 0 := by
    split_ifs with d
    · subst j
      simp only [A,← sq]
      exact sampled_integral (measurePreserving_eval (fun _ : Fin m => μ) i) (tame_sq u).1
    have t := sampled_integral (iid_pair μ d)
      (g:=fun x => f x.1 * f x.2) ((u.1.comp measurable_fst).mul (u.1.comp measurable_snd))
    rw [integral_prod_mul f f,z,zero_mul] at t
    exact t
  have r (x : Fin m → P) : (∑ i, f (x i))^2 = ∑ i, ∑ j, A i j x := by
    rw [sq,Finset.sum_mul];simp_rw [Finset.mul_sum];rfl
  simp_rw [r]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => k i j]
  simp_rw [integral_finsetSum _ fun j _ => k _ j,b]
  simp

-- REPORTS
end SK
end
end
#check SK.flat_integral
#print axioms SK.flat_integral
#check SK.finite_tame
#print axioms SK.finite_tame
#check SK.iid_pair
#print axioms SK.iid_pair
#check SK.centered_column
#print axioms SK.centered_column
