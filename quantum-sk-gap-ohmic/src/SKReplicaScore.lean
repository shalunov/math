module
public import SKGaussianTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {b f : P → ℝ} {F : ι → P → ℝ}
variable {k : ℕ}
variable {T : (Fin k → P) → ℝ}

def lineLaw (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (u : ℝ) (g : ι → ℝ) :=
  reweight μ (gScore b F (fun _ => u) 0 g)

def panelLoad (k : ℕ) (F : ι → P → ℝ) (i : ι) (x : Fin k → P) := many (F i) x

omit [MeasurableSpace P] in
theorem many_score (b : P → ℝ) (F : ι → P → ℝ) (k : ℕ) (u : ℝ) (g : ι → ℝ) :
    many (k:=k) (gScore b F (fun _ => u) 0 g) =
      gScore (many b) (panelLoad k F) (fun _ => u) 0 g := by
  funext x
  simp only [many,gScore,panelLoad,Pi.zero_apply,zero_mul,add_zero,sum_add_distrib,Finset.mul_sum,sum_const_zero]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun (j : Fin k) (i : ι) =>
    u * g i * F i (x j))]

theorem many_avg (h : Tame b) (l : ∀ i, Tame (F i)) (u : ℝ) (g : ι → ℝ)
    (T : (Fin k → P) → ℝ) :
    gAvg (iidPaths μ k) (many b) (panelLoad k F) (fun _ => u) 0 T g =
      ∫ x, T x ∂iidPaths (lineLaw μ b F u g) k := by
  rw [lineLaw,iid_tilt (score_tame h l _ _ _),many_score,reweight_int
    (score_tame (F:=panelLoad k F) (many_tame k h) (fun i => many_tame k (l i)) _ _ _)]
  rfl

theorem many_expect (h : Tame f) (k : ℕ) :
    (∫ x, many f x ∂iidPaths μ k) = k * ∫ p, f p ∂μ := by
  have a (i : Fin k) : MeasurePreserving (fun x : Fin k → P => x i) (iidPaths μ k) μ :=
    measurePreserving_eval _ i
  rw [show many f = (fun x : Fin k → P => ∑ i, f (x i)) from rfl,
    integral_finsetSum _ (fun i _ => tame_int (pair_tame h (measurable_pi_apply i)))]
  have v (i : Fin k) : (∫ x, f (x i) ∂iidPaths μ k) = ∫ p, f p ∂μ := by
    have j := (tame_int (μ:=μ) h).1
    rw [← (a i).map_eq] at j
    exact (integral_map (a i).measurable.aemeasurable j).symm.trans (by rw [(a i).map_eq])
  simp [v]

-- REPORTS
end SK
end
end
#check SK.many_score
#print axioms SK.many_score
#check SK.many_avg
#print axioms SK.many_avg
#check SK.many_expect
#print axioms SK.many_expect
