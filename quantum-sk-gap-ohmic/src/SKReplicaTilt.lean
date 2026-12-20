module
public import SKSelectedResponse

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {b f : P → ℝ} {F : ι → P → ℝ}
variable {k : ℕ}

def iidPaths (μ : Measure P) (k : ℕ) := Measure.pi (fun _ : Fin k => μ)
instance (μ : Measure P) [IsProbabilityMeasure μ] (k : ℕ) : IsProbabilityMeasure (iidPaths μ k) := by
  unfold iidPaths; infer_instance

def many (b : P → ℝ) (x : Fin k → P) := ∑ j, b (x j)

theorem many_tame (k : ℕ) (h : Tame b) : Tame (many (k:=k) b) :=
  tame_sum (F:=fun (j : Fin k) (x : Fin k → P) => b (x j)) (fun i => pair_tame h (measurable_pi_apply i))

theorem many_mass (μ : Measure P) [IsProbabilityMeasure μ] (k : ℕ) (b : P → ℝ) :
    expoZ (iidPaths μ k) (many b) = expoZ μ b ^ k := by
  simp only [expoZ,many,Real.exp_sum,iidPaths]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin k => fun p => Real.exp (b p))]
  simp

theorem iid_tilt (h : Tame b) (k : ℕ) :
    iidPaths (reweight μ b) k = reweight (iidPaths μ k) (many b) := by
  have := reweight_prob μ h
  have := reweight_prob (iidPaths μ k) (many_tame k h)
  apply Measure.pi_eq
  intro S m
  rw [← ofReal_measureReal, reweight_real (many_tame k h) (MeasurableSet.univ_pi m),
    many_mass]
  have a (x : Fin k → P) :
      (Set.univ.pi S).indicator (fun x => Real.exp (many b x)) x =
        ∏ j, (S j).indicator (fun p => Real.exp (b p)) (x j) := by
    by_cases y : ∀ j, x j ∈ S j
    · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr y)]
      simp [many, Real.exp_sum,y]
    · rw [Set.indicator_of_notMem (mt Set.mem_univ_pi.mp y)]
      push Not at y
      obtain ⟨j,jh⟩ := y
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem jh _)).symm
  rw [← integral_indicator (MeasurableSet.univ_pi m)]
  simp_rw [a]
  rw [iidPaths,integral_fintype_prod_eq_prod
    (fun j : Fin k => (S j).indicator (fun p => Real.exp (b p)))]
  have w (i) := ofReal_measureReal (μ:=reweight μ b) (s:=S i)
  simp_rw [← w,reweight_real h (m _), ← integral_indicator (m _)]
  rw [← ENNReal.ofReal_prod_of_nonneg,Finset.prod_div_distrib]
  · simp
  · intro i _
    exact div_nonneg (integral_nonneg (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le))) (expo_pos h).le

-- REPORTS
end SK
end
end
#check SK.many_tame
#print axioms SK.many_tame
#check SK.many_mass
#print axioms SK.many_mass
#check SK.iid_tilt
#print axioms SK.iid_tilt
