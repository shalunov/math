module
public import SKTJet

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem jet_second_bounds (a : heatSmooth F) (x : ℝ) (e : |t| ≤ 1) :
    0 ≤ (deriv F (x+t)-deriv F x)*t ∧
    (deriv F (x+t)-deriv F x)*t ≤ t^2*(1+2*|t|) := by
  have j := jet_secant (a x) e
  have b := jet_secant (a (x+t)) (h:= -t) (by rwa [abs_neg])
  rw [add_neg_cancel_right] at b
  simp only [jetError,neg_sq,abs_neg] at b j
  constructor <;> linarith

theorem jet_curvature (a : heatSmooth F) (x : ℝ) : |deriv (deriv F) x| ≤ 1 := by
  by_cases e : DifferentiableAt ℝ (deriv F) x
  · have v := (hasDerivAt_iff_tendsto_slope_zero.mp e.hasDerivAt).abs
    have w : Tendsto (fun t : ℝ => 1+2*|t|) (𝓝[≠] 0) (𝓝 1) := by
      simpa using ((show Continuous (fun t : ℝ => 1+2*|t|) by fun_prop).continuousWithinAt
        (x:=0) (s:={0}ᶜ)).tendsto
    apply le_of_tendsto_of_tendsto v w
    filter_upwards [jet_near] with t h
    have j := jet_second_bounds a x h.2
    simp only [smul_eq_mul,← div_eq_inv_mul,abs_div]
    rw [div_le_iff₀ (abs_pos.mpr h.1)]
    apply le_of_mul_le_mul_right _ (abs_pos.mpr h.1)
    rw [← abs_mul,abs_of_nonneg j.1,mul_assoc,← sq,sq_abs,mul_comm (1+2*|t|)]
    exact j.2
  rw [deriv_zero_of_not_differentiableAt e,abs_zero]
  exact zero_le_one

theorem jet_pass {Y : ℕ → ℝ → ℝ} {x : ℝ} (a : ∀ i, heatSmooth (Y i))
    (e : ∀ y, Tendsto (fun i => Y i y) atTop (𝓝 (F y)))
    (b : Tendsto (fun i => deriv (Y i) x) atTop (𝓝 u)) : heatJet F x u := by
  refine ⟨le_of_tendsto b.abs (Eventually.of_forall fun i => (a i x).1),fun h v => ?_⟩
  have j := (e (x+h)).sub (e x)
  exact ⟨le_of_tendsto_of_tendsto (b.mul_const _) j
    (Eventually.of_forall fun i => ((a i x).2 h v).1),
    le_of_tendsto_of_tendsto j.rexp (((b.mul_const h).const_add 1).add_const (jetError h))
    (Eventually.of_forall fun i => ((a i x).2 h v).2)⟩

theorem jet_closed {Y : ℕ → ℝ → ℝ} (a : ∀ i, heatSmooth (Y i))
    (e : ∀ y, Tendsto (fun i => Y i y) atTop (𝓝 (F y))) :
    heatSmooth F := by
  intro x
  obtain ⟨v,_,k,p,u⟩ := isCompact_Icc.tendsto_subseq (x:=fun i => deriv (Y i) x)
    (fun i => abs_le.mp (a i x).1)
  have h := jet_pass (Y:=Y ∘ k) (fun _ => a _) (fun y => (e y).comp p.tendsto_atTop) u
  rw [(jet_slope h).deriv]
  exact h

-- REPORTS
end SK
end
end
#check SK.jet_second_bounds
#print axioms SK.jet_second_bounds
#check SK.jet_curvature
#print axioms SK.jet_curvature
#check SK.jet_pass
#print axioms SK.jet_pass
#check SK.jet_closed
#print axioms SK.jet_closed
