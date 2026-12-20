module
public import SKFCircle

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


open ScalarCascade
variable {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}
variable {w₀ : GridSpace β} {hg : 0 ≤ Γ} {ν : ProbabilityMeasure (GridSpace β)}

theorem sampled_susceptibility (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (j : GridGood Γ hb w₀) (m : unitProfile Γ hb w₀ =ᵐ[clock2] D)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z) :
    let X := shiftedMark (β^2/4) 0 D
    let α := overlapMarginal ρ
    let q := z.val
    let R := fun t => profile Γ hb w₀ t - q
    let χ := fun y => deriv (fun h => deriv (terminalLog Γ β X q) (β*h)) (y/β)
    ∃ η, actualForward hg hb X α η ∧ HeatFlow Γ β X α q (backwardHeat Γ β X α) η ∧
      (∀ t ∈ lawSupport α, momentAt (backwardHeat Γ β X α) η t = t) ∧
      q = (∫ y, (printedTerminalMean Γ β X q y)^2 ∂(η q).toMeasure) ∧
      (∀ J : Kern, inner ℝ J D = ∫ y, ∫ ξ, inner ℝ J (Qblock β ξ)
        ∂conditionalSite Γ β X q y ∂(η q).toMeasure) ∧
      (∫ t in (0:ℝ)..β, R t) = (∫ y, χ y ∂(η q).toMeasure) ∧
      (∫ t in (0:ℝ)..β, R t) ∈ Set.Ioc (0:ℝ) 1 ∧
      (∫ y, (χ y)^2 ∂(η q).toMeasure) ≤ 1 := by
  intro X α q R χ
  obtain ⟨η,a,H,_,_,C,k,_⟩ := selected_forward hg hb e d s p
  have l := sk_marked_susceptibility hg hb e d s p a
  obtain ⟨_,r,v,b,h⟩ := l
  have y : χ = fun t => β * deriv (printedTerminalMean Γ β X q) t := by
    funext t
    unfold χ
    rw [(physical_terminal_slope hg hb X q (t/β)).deriv,mul_div_cancel₀ _ hb.ne']
  refine ⟨η,a,H,fun _ ht => (C _ ht).2,k,sk_marked_diagonal hg hb e d s p a,?_⟩
  rw [y,show (∫ t in (0:ℝ)..β, R t) = _ from residual_mass hg hb j m q]
  exact ⟨v,⟨mul_pos hb (sub_pos.mpr r),b⟩,h⟩

theorem sampled_optimizer (l : GridLimit hg hb ν) :
    ∀ᵐ w₀ ∂ν.toMeasure, GridGood Γ hb w₀ ∧
      (∃! τ, FoldedLaw β (profile Γ hb w₀) τ) ∧
      ∃ D ∈ optimizerSet β (physicalF Γ β) 0, unitProfile Γ hb w₀ =ᵐ[clock2] D := by
  filter_upwards [realization_folded l,grid_contact (physicalF_exact hg hb) l] with w h v
  obtain ⟨D,r,d,_⟩ := v
  exact ⟨h.1,h.2.2,D,d,r⟩

theorem sampled_residual_sign (l : GridLimit hg hb ν)
    (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (b : Γ*β ≤ Real.exp (-(β^2))) :
    ∀ᵐ w₀ ∂ν.toMeasure, ∃ D ∈ optimizerSet β (physicalF Γ β) 0,
      unitProfile Γ hb w₀ =ᵐ[clock2] D ∧
      ∀ N v ρ z, SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ →
        AdmissibleTop hb D (overlapMarginal ρ) z →
        ∀ t ∈ Set.Icc 0 β, 0 < profile Γ hb w₀ t - z.val := by
  filter_upwards [sampled_optimizer l] with w h
  obtain ⟨j,_,D,d,m⟩ := h
  exact ⟨D,d,m,fun _ _ _ _ s p =>
    physical_small_field_sign hg hb j b (top_barrier hg hb e.2 d s p).2⟩
-- REPORTS
end SK
end
end
#check SK.sampled_susceptibility
#print axioms SK.sampled_susceptibility
#check SK.sampled_optimizer
#print axioms SK.sampled_optimizer
#check SK.sampled_residual_sign
#print axioms SK.sampled_residual_sign
