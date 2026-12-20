module
public import SKRMinimizer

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

def spinConnected (ν : Measure SingleLoop) (s t : ℝ) :=
  (∫ p, spin p 0 s * spin p 0 t ∂ν) -
    (∫ p, spin p 0 s ∂ν) * (∫ p, spin p 0 t ∂ν)

theorem minimizing_top (hg : 0 ≤ Γ) (hb : 0 < β)
    (l : continuumPrice Γ β X α = physicalF Γ β X)
    (p : AdmissibleTop hb D α z) (a : actualForward hg hb X α η) :
    z.val = (∫ y, (printedTerminalMean Γ β X z.val y)^2 ∂(η z.val).toMeasure) := by
  have H := actual_heat_flow a p
  have c := forward_minimizer a p l.le
  have j := (moment_contact hg hb p H c _ (support_top p)).2
  rw [moment_terminal hg hb H ⟨le_rfl,z.property.2⟩] at j
  exact j.symm

theorem minimizing_connected (hg : 0 ≤ Γ) (j : GridGood Γ hb w)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : let X := shiftedMark (β^2/4) 0 D
         continuumPrice Γ β X α = physicalF Γ β X)
    (p : AdmissibleTop hb D α z)
    (a : actualForward hg hb (shiftedMark (β^2/4) 0 D) α η)
    (r : unitProfile Γ hb w =ᵐ[clock2] D)
    (hs : s ∈ Set.Icc 0 β) (ht : t ∈ Set.Icc 0 β) :
    let X := shiftedMark (β^2/4) 0 D
    profile Γ hb w |s-t| - z.val =
      ∫ y, spinConnected (conditionalSite Γ β X z.val y) s t ∂(η z.val).toMeasure := by
  intro X
  have c (y : ℝ) : spinConnected (conditionalSite Γ β X z.val y) s t =
      siteDyad Γ β X z.val y (s/β,t/β) - (printedTerminalMean Γ β X z.val y)^2 := by
    rw [spinConnected,stationary_mean hg j r _ _ hs,stationary_mean hg j r _ _ ht,
      site_pair_formula,sq (printedTerminalMean Γ β X z.val y)]
    simp only [X,mul_div_cancel₀ _ hb.ne']
  have k : Tame (fun y => siteDyad Γ β X z.val y (s/β,t/β)) :=
    tame_col (site_dyad_tame hg hb _ _) _
  simp_rw [c]
  rw [integral_sub (tame_int k) (tame_int (mean_square_tame hg hb X z.val)),
    ← minimizing_top hg hb l p a,minimizing_pair hg hb d l p a r hs ht]
  simp only [X,site_pair_formula,mul_div_cancel₀ _ hb.ne']

theorem minimizing_physical_row (hg : 0 ≤ Γ) (j : GridGood Γ hb w)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (r : unitProfile Γ hb w =ᵐ[clock2] D)
    (p : AdmissibleTop hb D α z)
    (l : let X := shiftedMark (β^2/4) 0 D
         continuumPrice Γ β X α = physicalF Γ β X) :
    let X := shiftedMark (β^2/4) 0 D
    ∃ η, actualForward hg hb X α η ∧ HeatFlow Γ β X α z.val (backwardHeat Γ β X α) η ∧
      z.val = (∫ y, (printedTerminalMean Γ β X z.val y)^2 ∂(η z.val).toMeasure) ∧
      (∀ t ∈ Set.Icc 0 β, profile Γ hb w t - z.val =
        ∫ y, spinConnected (conditionalSite Γ β X z.val y) 0 t ∂(η z.val).toMeasure) ∧
      β^2 * (∫ y, (deriv (printedTerminalMean Γ β X z.val) y)^2 ∂(η z.val).toMeasure) ≤ 1 := by
  intro X
  obtain ⟨η,a⟩ := construct_forward hg hb X α
  refine ⟨η,a,actual_heat_flow a p,minimizing_top hg hb l p a,?_,forward_stability a p l.le⟩
  intro t ht
  simpa only [zero_sub,abs_neg,abs_of_nonneg ht.1] using
    minimizing_connected hg j d l p a r ⟨le_rfl,hb.le⟩ ht

-- REPORTS
end SK
end
end
#check SK.minimizing_top
#print axioms SK.minimizing_top
#check SK.minimizing_connected
#print axioms SK.minimizing_connected
#check SK.minimizing_physical_row
#print axioms SK.minimizing_physical_row
