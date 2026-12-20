module
public import SKReplicaCenter

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {b f : P → ℝ} {F : ι → P → ℝ}
variable {k : ℕ}
variable {T : (Fin k → P) → ℝ}

def fieldTest (F : ι → P → ℝ) (e : Fin k) (T : (Fin k → P) → ℝ)
    (g : ι → ℝ) (ν : Measure P) :=
  ∫ x, T x * (∑ i, g i * F i (x e)) ∂iidPaths ν k

def dotTest (F : ι → P → ℝ) (e : Fin k) (T : (Fin k → P) → ℝ) (ν : Measure P) :=
  ∫ x, T x * ((∑ j, rowDot F (x e) (x j)) - k * ∫ p, rowDot F (x e) p ∂ν) ∂iidPaths ν k

theorem replica_parts (h : Tame b) (l : ∀ i, Tame (F i)) (u : ℝ) (e : Fin k) (w : Tame T) :
    (∫ g, fieldTest F e T g (lineLaw μ b F u g) ∂white ι) =
      u * ∫ g, dotTest F e T (lineLaw μ b F u g) ∂white ι := by
  let W := fun i (x : Fin k → P) => T x * F i (x e)
  let A := fun i (g : ι → ℝ) => g i * gAvg (iidPaths μ k) (many b) (panelLoad k F)
    (fun _ => u) 0 (W i) g
  let B := fun i => gCovTest (iidPaths μ k) (many b) (panelLoad k F) u i (W i)
  have v (i) : Tame (W i) := tame_mul w (pair_tame (l _) (measurable_pi_apply _))
  have y (g) : IsProbabilityMeasure (lineLaw μ b F u g) :=
    reweight_prob μ (score_tame h l _ _ _)
  have r (g : ι → ℝ) : fieldTest F e T g (lineLaw μ b F u g) = ∑ i, A i g := by
    have := y g
    have t (x : Fin k → P) : T x * (∑ i, g i * F i (x e)) = ∑ i, g i * W i x := by
      simp only [W,Finset.mul_sum,mul_left_comm (T x)]
    simp only [fieldTest,t,A,many_avg h l]
    rw [integral_finsetSum _ (fun i _ => (tame_int (v i)).const_mul (g i))]
    simp_rw [integral_const_mul]
  have s (g : ι → ℝ) : dotTest F e T (lineLaw μ b F u g) = ∑ i, B i g := by
    let ν := lineLaw μ b F u g
    have : IsProbabilityMeasure ν := y g
    have t (x : Fin k → P) : T x * ((∑ j, rowDot F (x e) (x j)) -
        k * ∫ p, rowDot F (x e) p ∂ν) = ∑ i, W i x * panelDiff F ν i x := by
      rw [← panel_dot l,Finset.mul_sum]
      simp only [W,mul_assoc]
    change dotTest F e T ν = _
    simp only [dotTest,t,B,panel_cov h l u _ (v _)]
    exact integral_finsetSum _ fun i _ => tame_int (tame_mul (v i) (diff_tame k l ν i))
  simp_rw [r,s]
  rw [integral_finsetSum (f:=A) _ (fun i _ => test_product (many_tame k h) (panel_tame k l) u i (v i)),
    integral_finsetSum (f:=B) _ (fun i _ => tame_int (test_tame (many_tame k h)
      (panel_tame k l) u i (v i))),Finset.mul_sum]
  exact sum_congr rfl fun i _ => gaussian_test_parts (many_tame k h) (panel_tame k l) u i (v i)

-- REPORTS
end SK
end
end
#check SK.replica_parts
#print axioms SK.replica_parts
