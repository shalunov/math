module
public import SKFDirectional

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


def conditionalSite (Γ β : ℝ) (X : Kern) (q y : ℝ) :=
  reweight (freeLoops 1 Γ β) (spinExp β X q y)

theorem conditional_prob (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) :
    IsProbabilityMeasure (conditionalSite Γ β X q y) := by
  have := free_prob hg hb 1
  exact reweight_prob _ (spin_bounded ..)

theorem conditional_pair (hg : 0 ≤ Γ) (hb : 0 < β) (X J : Kern) (q y : ℝ) :
    (∫ p, inner ℝ J (Qblock β p) ∂conditionalSite Γ β X q y) = testedSite Γ β X J q y := by
  have := free_prob hg hb 1
  rw [conditionalSite,reweight_int (spin_bounded ..)]
  simp [testedSite,expoE,localMark]

variable {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}
variable {η : ℝ → ProbabilityMeasure ℝ}

theorem selected_diagonal_test (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z)
    (a : actualForward hg hb (shiftedMark (β^2/4) 0 D) (overlapMarginal ρ) η)
    (J : Kern) :
    let X := shiftedMark (β^2/4) 0 D
    (∫ y, testedSite Γ β X J z.val y ∂(η z.val).toMeasure) = inner ℝ J D := by
  intro X
  let ν := η z.val
  let G := fun (t : ℝ) => ∫ y, Real.exp
      (terminalLog Γ β (X + t • J) z.val y - terminalLog Γ β X z.val y) ∂ν.toMeasure
  have j := (averaged_direction hg hb X J z.val ν).sub
    ((hasDerivAt_id' 0).mul_const (inner ℝ J D))
  have i : ∀ᵐ y ∂overlapMarginal ρ, 0 ≤ y.val := by
    filter_upwards [Measure.support_mem_ae] with y h
    exact (p.2.1 y h).1
  have m : IsLocalMin (fun t => G t - t * inner ℝ J D) 0 := by
    apply Eventually.of_forall
    intro t
    have v := base_tangent hg hb d (X+t • J)
    rw [show ringField β 1 D = X by simp [X,ringField,circleScale,shiftedMark],
      add_sub_cancel_left,real_inner_smul_left] at v
    have h : t * inner ℝ J D ≤ continuumPrice Γ β (X+t • J) (overlapMarginal ρ) -
        continuumPrice Γ β X (overlapMarginal ρ) := by
      rw [(selected_minimum hg hb e d s).1]
      exact v.trans (sub_le_sub (continuum_upper hg hb _ i) le_rfl)
    have l : t * inner ℝ J D + 1 ≤ G t :=
      (Real.add_one_le_exp _).trans ((Real.exp_le_exp.mpr h).trans (reprice_top a p _))
    change G 0 - 0 * inner ℝ J D ≤ G t - t * inner ℝ J D
    have w : G 0 = 1 := by simp [G]
    linarith
  simpa only [one_mul] using sub_eq_zero.mp (m.hasDerivAt_eq_zero j)

theorem sk_marked_diagonal (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z)
    (a : actualForward hg hb (shiftedMark (β^2/4) 0 D) (overlapMarginal ρ) η) :
    let X := shiftedMark (β^2/4) 0 D
    ∀ J : Kern, inner ℝ J D = ∫ y, ∫ ξ, inner ℝ J (Qblock β ξ)
      ∂conditionalSite Γ β X z.val y ∂(η z.val).toMeasure := by
  intro X J
  simp_rw [conditional_pair hg hb]
  exact (selected_diagonal_test hg hb e d s p a J).symm

-- REPORTS
end SK
end
end
#check SK.conditional_prob
#print axioms SK.conditional_prob
#check SK.conditional_pair
#print axioms SK.conditional_pair
#check SK.selected_diagonal_test
#print axioms SK.selected_diagonal_test
#check SK.sk_marked_diagonal
#print axioms SK.sk_marked_diagonal
