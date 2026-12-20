module
public import SKMPrivate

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

def avgLoss (c : Pattern m l) (r : ℕ → ℝ) (F : ℝ → P → ℝ) (z : Batch P m l) :=
  ∫ i, markLoss c r F z i ∂flat m

def drawMoment (ρ : ProbabilityMeasure ReplicaTape) (k l : ℕ) (r : ℕ → ℝ)
    (μ : Measure P) (F : ℝ → P → ℝ) (m n : ℕ) :=
  mixKeys ρ k (fun c : Pattern m l => ∫ z, avgLoss c r F z ^ n ∂batchLaw μ m l)

theorem avg_loss_range [NeZero m] (h : boundedBranch L F) (c : Pattern m l) (r : ℕ → ℝ)
    (z : Batch P m l) : |avgLoss c r F z| ≤ lossY L := by
  apply mark_expect_bound
  filter_upwards with i
  have b := loss_range (h.2 (field r z.1 (c i)) (z.2 i))
  exact (abs_of_nonneg b.1).trans_le b.2

set_option maxHeartbeats 520000 in
theorem moment_expansion (h : boundedBranch L F) (c : Pattern m l) (r : ℕ → ℝ)
    (μ : Measure P) [IsProbabilityMeasure μ] (n : ℕ) :
    (∫ z, avgLoss c r F z ^ n ∂batchLaw μ m l) =
      drawAvg (n:=n) (sampledTerm c r μ F) := by
  simp only [avgLoss,flat_integral,div_pow,Fintype.sum_pow,drawAvg,sampledTerm]
  rw [integral_div,integral_finsetSum (Finset.univ : Finset (Fin n → Fin m)) (fun e _ => tame_int
    (prod_tame (f:=fun i z => markLoss c r F z (e i)) _ fun i => markLoss_tame h c r (e i)))]

theorem draw_expansion (h : boundedBranch L F) (ρ : ProbabilityMeasure ReplicaTape) (k l m n : ℕ)
    (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ] :
    drawMoment ρ k l r μ F m n = drawAvg (n:=n)
      (fun e => mixKeys ρ k (fun c : Pattern m l => sampledTerm c r μ F e)) := by
  unfold drawMoment mixKeys
  simp_rw [moment_expansion h,drawAvg]
  rw [integral_div,integral_finsetSum (Finset.univ : Finset (Fin n → Fin m)) (fun e _ => tame_int
    (shape_tame (keys_meas k) (fun c : Pattern m l => sampledTerm c r μ F e)))]

theorem moment_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) {z : ↥Band}
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (k n : ℕ) (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ]
    (h : boundedBranch L F) :
    Tendsto (fun m => drawMoment ρ k (meshIndex k z) r μ F m n) atTop
      (𝓝 (mixKeys ρ k (fun c : Pattern n (meshIndex k z) => bundle c r (lossMom μ F)))) := by
  simp_rw [draw_expansion h,← private_mix hg hb s a k n r μ h]
  have b (m) (e : Fin n → Fin m) :
      |mixKeys ρ k (fun c : Pattern m (meshIndex k z) => sampledTerm c r μ F e)| ≤ 1 :=
    mark_expect_bound (Eventually.of_forall fun _ => draw_term_bound h _ _ _ _)
  exact draw_limit (L:=2) (fun _ _ he => term_mix hg hb s k _ r μ h he)
    (fun m e => (abs_sub ..).trans ((add_le_add (b m e) (b n id)).trans (by norm_num)))

-- REPORTS
end SK
end
end
#check SK.avg_loss_range
#print axioms SK.avg_loss_range
#check SK.moment_expansion
#print axioms SK.moment_expansion
#check SK.draw_expansion
#print axioms SK.draw_expansion
#check SK.moment_limit
#print axioms SK.moment_limit
