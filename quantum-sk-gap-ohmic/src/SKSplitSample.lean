module
public import SKCovarianceLog

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

open MeasurableSpace

theorem sample_product {Q : Type} [MeasurableSpace Q] (μ : Measure P) [IsProbabilityMeasure μ]
    (ν : Measure Q) [IsProbabilityMeasure ν] (m : ℕ) :
    MeasurePreserving (fun z : (Fin m → P) × (Fin m → Q) => fun i => (z.1 i,z.2 i))
      ((iidPaths μ m).prod (iidPaths ν m)) (iidPaths (μ.prod ν) m) := by
  let f := fun z : (Fin m → P) × (Fin m → Q) => fun i => (z.1 i,z.2 i)
  have d : Measurable f := by unfold f;fun_prop
  refine ⟨d,Eq.symm ?_⟩
  refine Measure.pi_eq_generateFrom (μ:=fun _ : Fin m => μ.prod ν)
    (fun _ => (generateFrom_eq_prod generateFrom_measurableSet generateFrom_measurableSet
      μ.toFiniteSpanningSetsIn.isCountablySpanning ν.toFiniteSpanningSetsIn.isCountablySpanning))
    (fun _ => isPiSystem_measurableSet.prod isPiSystem_measurableSet)
    (fun _ => μ.toFiniteSpanningSetsIn.prod ν.toFiniteSpanningSetsIn) ?_
  intro S h
  choose A a B b e using h
  have eq : f ⁻¹' (Set.pi Set.univ S) = (Set.pi Set.univ A) ×ˢ (Set.pi Set.univ B) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
    simp_rw [← e]
    simp [f,forall_and]
  have u (i : Fin m) : MeasurableSet (S i) := by rw [← e];exact (a i).prod (b i)
  rw [Measure.map_apply d (MeasurableSet.univ_pi u),eq,Measure.prod_prod,iidPaths,iidPaths,
    Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← e,Measure.prod_prod]

theorem split_wick [NeZero m] {Q : Type} [MeasurableSpace Q] (ν : Measure Q) [IsProbabilityMeasure ν]
    {G : ι → P × Q → ℝ} (k : ∀ i, Tame (G i)) (r : ∀ p q, rowDot G p q ≤ C)
    (c : 0 ≤ C) {t : ℝ} (a : 0 < t) :
    |(∫ x, ∫ y, empiricalWick G (fun i => (x i,y i)) ∂iidPaths ν m ∂iidPaths μ m) -
      wickValue (μ.prod ν) (fun _ => 0) G| ≤ samplingBill C t m := by
  have l := sample_product μ ν m
  have j := empirical_int (μ:=μ.prod ν) (m:=m) k r c
  have e := l.integrable_comp_of_integrable j
  have q := (integral_prod _ e).symm.trans (sampled_integral l (empirical_wick_meas k m))
  exact (congrArg (fun z => |z - wickValue (μ.prod ν) (fun _ => 0) G|) q).trans_le
    (log_sampling k r c a)

-- REPORTS
end SK
end
end
#check SK.sample_product
#print axioms SK.sample_product
#check SK.split_wick
#print axioms SK.split_wick
