module
public import SKRContinuity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


open ScalarCascade
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
variable {η : ℝ → ProbabilityMeasure ℝ}

theorem minimizing_diagonal_test (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : let X := shiftedMark (β^2/4) 0 D
         continuumPrice Γ β X α = physicalF Γ β X)
    (p : AdmissibleTop hb D α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) 0 D) α η)
    (J : Kern) :
    let X := shiftedMark (β^2/4) 0 D
    (∫ y, testedSite Γ β X J z.val y ∂(η z.val).toMeasure) = inner ℝ J D := by
  intro X
  let ν := η z.val
  let G := fun (t : ℝ) => ∫ y, Real.exp
      (terminalLog Γ β (X + t • J) z.val y - terminalLog Γ β X z.val y) ∂ν.toMeasure
  have j := (averaged_direction hg hb X J z.val ν).sub
    ((hasDerivAt_id' 0).mul_const (inner ℝ J D))
  have i : ∀ᵐ y ∂α, 0 ≤ y.val := by
    filter_upwards [Measure.support_mem_ae] with y h
    exact (p.2.1 y h).1
  have m : IsLocalMin (fun t => G t - t * inner ℝ J D) 0 := by
    apply Eventually.of_forall
    intro t
    have v := base_tangent hg hb d (X+t • J)
    rw [show ringField β 1 D = X by simp [X,ringField,circleScale,shiftedMark],
      add_sub_cancel_left,real_inner_smul_left] at v
    have h : t * inner ℝ J D ≤ continuumPrice Γ β (X+t • J) α -
        continuumPrice Γ β X α := by
      rw [l]
      exact v.trans (sub_le_sub (continuum_upper hg hb _ i) le_rfl)
    have l : t * inner ℝ J D + 1 ≤ G t :=
      (Real.add_one_le_exp _).trans ((Real.exp_le_exp.mpr h).trans (reprice_top a p _))
    change G 0 - 0 * inner ℝ J D ≤ G t - t * inner ℝ J D
    have w : G 0 = 1 := by simp [G]
    linarith
  simpa only [one_mul] using sub_eq_zero.mp (m.hasDerivAt_eq_zero j)

theorem minimizing_diagonal_square (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : let X := shiftedMark (β^2/4) 0 D
         continuumPrice Γ β X α = physicalF Γ β X)
    (p : AdmissibleTop hb D α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) 0 D) α η)
    (r : unitProfile Γ hb w =ᵐ[clock2] D) :
    let X := shiftedMark (β^2/4) 0 D
    EqOn (unitProfile Γ hb w) (averagedDyad Γ β X z.val (η z.val))
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
  intro X
  have m := averaged_dyad_mem hg hb X z.val (η z.val)
  have k : D = m.toLp _ := by
    apply ext_inner_left ℝ
    intro J
    refine Eq.trans ?_ (dyad_fubini hg hb X J _ _).symm
    simp_rw [conditional_pair hg hb]
    exact (minimizing_diagonal_test hg hb d l p a J).symm
  exact square_ext (unit_cont hg hb w) (averaged_continuous hg hb _ _ _)
    (r.trans ((Lp.ext_iff.mp k).trans m.coeFn_toLp))

theorem minimizing_pair (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : let X := shiftedMark (β^2/4) 0 D
         continuumPrice Γ β X α = physicalF Γ β X)
    (p : AdmissibleTop hb D α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) 0 D) α η)
    (r : unitProfile Γ hb w =ᵐ[clock2] D)
    (hs : s ∈ Set.Icc 0 β) (ht : t ∈ Set.Icc 0 β) :
    let X := shiftedMark (β^2/4) 0 D
    profile Γ hb w |s-t| =
      ∫ y, ∫ ξ, spin ξ 0 s * spin ξ 0 t ∂conditionalSite Γ β X z.val y ∂(η z.val).toMeasure := by
  have v (x : ℝ) (h : x ∈ Set.Icc 0 β) : x/β ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg h.1 hb.le,(div_le_one hb).mpr h.2⟩
  have c := minimizing_diagonal_square hg hb d l p a r
    (x:=(s/β,t/β)) ⟨v s hs,v t ht⟩
  simpa only [unitProfile,limitQ,averagedDyad,site_pair_formula,mul_div_cancel₀ _ hb.ne'] using c

-- REPORTS
end SK
end
end
#check SK.minimizing_diagonal_test
#print axioms SK.minimizing_diagonal_test
#check SK.minimizing_diagonal_square
#print axioms SK.minimizing_diagonal_square
#check SK.minimizing_pair
#print axioms SK.minimizing_pair
