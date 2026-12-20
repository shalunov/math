module
public import SKRExponential

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

theorem conditional_at_cut (hg : 0 ≤ Γ) (j : GridGood Γ hb w)
    (d : unitProfile Γ hb w =ᵐ[clock2] D) (q y : ℝ) (ht : t ∈ Set.Icc 0 β) :
    let μ := conditionalSite Γ β (shiftedMark (β^2/4) 0 D) q y
    (∫ p, spin p 0 0 ∂μ) = ∫ p, spin p 0 t ∂μ := by
  have k : β-t ∈ Set.Icc 0 β := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have b := conditional_word hg j d k q y [0] (by simp [hb.le])
  have r : cutAt β (β-t) 0 = t := by rw [cutAt,if_pos k.1];ring
  simpa only [pinWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,r] using b

theorem stationary_mean (hg : 0 ≤ Γ) (j : GridGood Γ hb w)
    (d : unitProfile Γ hb w =ᵐ[clock2] D) (q y : ℝ) (ht : t ∈ Set.Icc 0 β) :
    let X := shiftedMark (β^2/4) 0 D
    (∫ ξ, spin ξ 0 t ∂conditionalSite Γ β X q y) = printedTerminalMean Γ β X q y := by
  intro X
  let ν := conditionalSite Γ β X q y
  have := conditional_prob hg hb X q y
  have e : Integrable (Function.uncurry fun p : History 1 => fun r : ℝ => spin p 0 (β*r))
      (ν.prod clock) := tame_int (clock_signal β)
  rw [← conditional_mean hg hb,← conditional_at_cut hg j d q y ht]
  unfold timeMean
  rw [integral_integral_swap e]
  have k := integral_congr_ae (μ:=clock) (f:=fun _ => ∫ p, spin p 0 0 ∂ν)
    (g:=fun r => ∫ p, spin p 0 (β*r) ∂ν)
    (mem_unit_clock.mono fun x hx => conditional_at_cut hg j d q y (clock_duration hb hx))
  simpa only [integral_const,probReal_univ,one_smul] using k

theorem exact_stationary_next12 :
    ∀ {Γ β : ℝ} (_hg : 0 ≤ Γ) (hb : 0 < β) (w : GridSpace β),
    GridGood Γ hb w → ∀ D : Kern, unitProfile Γ hb w =ᵐ[clock2] D →
    let X := shiftedMark (β^2/4) 0 D
    ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ y, ∀ t ∈ Set.Icc 0 β,
    (∫ ξ, spin ξ 0 t ∂conditionalSite Γ β X q y) = printedTerminalMean Γ β X q y :=
  fun hg _ _ j _ d q _ y _ ht => stationary_mean hg j d q y ht

-- REPORTS
end SK
end
end
#check SK.conditional_at_cut
#print axioms SK.conditional_at_cut
#check SK.stationary_mean
#print axioms SK.stationary_mean
#check SK.exact_stationary_next12
#print axioms SK.exact_stationary_next12
