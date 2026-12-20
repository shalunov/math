module
public import SKReplicaScore

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {b f : P → ℝ} {F : ι → P → ℝ}
variable {k : ℕ}
variable {T : (Fin k → P) → ℝ}

def panelDiff (F : ι → P → ℝ) (ν : Measure P) (i : ι) (x : Fin k → P) :=
  panelLoad k F i x - k * ∫ p, F i p ∂ν

omit [Fintype ι] in
theorem panel_tame (k : ℕ) (l : ∀ i, Tame (F i)) (i : ι) : Tame (panelLoad k F i) :=
  many_tame k (l i)

omit [Fintype ι] in
theorem diff_tame (k : ℕ) (l : ∀ i, Tame (F i)) (ν : Measure P) (i : ι) :
    Tame (panelDiff (k:=k) F ν i) :=
  tame_sub (panel_tame k l i) (tame_const _)

theorem panel_cov (h : Tame b) (l : ∀ i, Tame (F i)) (u : ℝ) (i : ι) (w : Tame T) (g : ι → ℝ) :
    gCovTest (iidPaths μ k) (many b) (panelLoad k F) u i T g =
      ∫ x, T x * panelDiff F (lineLaw μ b F u g) i x ∂iidPaths (lineLaw μ b F u g) k := by
  have : IsProbabilityMeasure (lineLaw μ b F u g) := reweight_prob μ (score_tame h l _ _ _)
  rw [gCovTest,many_avg h l,many_avg h l,many_avg h l]
  simp only [panelDiff,mul_sub]
  rw [integral_sub (tame_int (tame_mul w (panel_tame k l i)))
    (tame_int (tame_mul w (tame_const _))),integral_mul_const]
  simp_rw [mul_comm (T _) (panelLoad _ _ _ _)]
  change _ - _ * (∫ x, many (F i) x ∂iidPaths (lineLaw μ b F u g) k) = _
  rw [many_expect (l i)]

theorem panel_dot (l : ∀ i, Tame (F i)) (e : Fin k) (x : Fin k → P) :
    ∑ i, F i (x e) * panelDiff F μ i x =
      (∑ j, rowDot F (x e) (x j)) - k * ∫ p, rowDot F (x e) p ∂μ := by
  simp only [panelDiff,panelLoad,many,rowDot,mul_sub,sum_sub_distrib,Finset.mul_sum]
  congr 1
  · exact Finset.sum_comm
  rw [integral_finsetSum (f:=fun i p => F i (x e)*F i p) _
    (fun i _ => (tame_int (l i)).const_mul _),Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [integral_const_mul,mul_left_comm]

-- REPORTS
end SK
end
end
#check SK.panel_tame
#print axioms SK.panel_tame
#check SK.diff_tame
#print axioms SK.diff_tame
#check SK.panel_cov
#print axioms SK.panel_cov
#check SK.panel_dot
#print axioms SK.panel_dot
