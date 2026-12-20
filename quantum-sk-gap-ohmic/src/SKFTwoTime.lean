module
public import SKFDyad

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


def averagedDyad (Γ β : ℝ) (X : Kern) (q : ℝ) (ν : ProbabilityMeasure ℝ) (v : ℝ × ℝ) :=
  ∫ y, siteDyad Γ β X q y v ∂ν.toMeasure

theorem averaged_dyad_mem (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) (ν : ProbabilityMeasure ℝ) :
    MemLp (averagedDyad Γ β X q ν) 2 clock2 := by
  obtain ⟨m,b,h⟩ := tame_avg (tame_swap (site_dyad_tame hg hb X q)) ν.toMeasure
  exact MemLp.of_bound m.aestronglyMeasurable b (Eventually.of_forall fun x =>
    (Real.norm_eq_abs _).trans_le (h x))

theorem dyad_fubini (hg : 0 ≤ Γ) (hb : 0 < β) (X J : Kern) (q : ℝ) (ν : ProbabilityMeasure ℝ) :
    inner ℝ J ((averaged_dyad_mem hg hb X q ν).toLp _) =
      ∫ y, ∫ ξ, inner ℝ J (Qblock β ξ) ∂conditionalSite Γ β X q y ∂ν.toMeasure := by
  have h (y : ℝ) : (∫ ξ, inner ℝ J (Qblock β ξ) ∂conditionalSite Γ β X q y) =
      ∫ t, J t * siteDyad Γ β X q y t ∂clock2 := by
    have := conditional_prob hg hb X q y
    simp_rw [test_repr]
    exact dyad_swap (A:=fun ξ => crossQ β ξ ξ) (one_dyad β) _
  simp_rw [h]
  rw [dyad_swap (A:=siteDyad Γ β X q) (site_dyad_tame hg hb _ _) J,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(averaged_dyad_mem hg hb X q ν).coeFn_toLp] with v hv
  rw [hv,Real.inner_apply]
  rfl

variable {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}
variable {η : ℝ → ProbabilityMeasure ℝ} {w₀ : GridSpace β}

theorem diagonal_pointwise_ae (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z)
    (a : actualForward hg hb (shiftedMark (β^2/4) 0 D) (overlapMarginal ρ) η) :
    let X := shiftedMark (β^2/4) 0 D
    D =ᵐ[clock2] averagedDyad Γ β X z.val (η z.val) := by
  intro X
  have m := averaged_dyad_mem hg hb X z.val (η z.val)
  have k : D = m.toLp _ := by
    apply ext_inner_left ℝ
    intro J
    exact (sk_marked_diagonal hg hb e d s p a J).trans (dyad_fubini hg hb X J _ _).symm
  exact (Lp.ext_iff.mp k).trans m.coeFn_toLp

theorem sampled_two_time (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (m : unitProfile Γ hb w₀ =ᵐ[clock2] D)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z)
    (a : actualForward hg hb (shiftedMark (β^2/4) 0 D) (overlapMarginal ρ) η) :
    let X := shiftedMark (β^2/4) 0 D
    let q := z.val
    ∀ᵐ v : ℝ × ℝ ∂clock2, profile Γ hb w₀ |β*v.1-β*v.2| - q =
      ∫ y, (∫ ξ, spin ξ 0 (β*v.1)*spin ξ 0 (β*v.2) ∂conditionalSite Γ β X q y) -
        (printedTerminalMean Γ β X q y)^2 ∂(η q).toMeasure := by
  intro X q
  have H := actual_heat_flow a p
  have c := forward_minimizer a p (selected_minimum hg hb e d s).1.le
  have j := (moment_contact hg hb p H c _ (support_top p)).2
  rw [moment_terminal hg hb H ⟨le_rfl,z.property.2⟩] at j
  filter_upwards [m.trans (diagonal_pointwise_ae hg hb e d s p a)] with v h
  have b (y) : (∫ ξ, spin ξ 0 (β*v.1)*spin ξ 0 (β*v.2) ∂conditionalSite Γ β X q y) =
      siteDyad Γ β X q y v := by simp [siteDyad,crossQ,overlap,spin]
  simp_rw [b]
  have b' : Tame (fun y => siteDyad Γ β X q y v) := tame_col (site_dyad_tame hg hb X q) v
  have j' : (∫ y, printedTerminalMean Γ β X q y ^ 2 ∂(η q).toMeasure) = q := j
  rw [integral_sub (tame_int b') (tame_int (mean_square_tame hg hb X q)),j']
  exact congrArg (· - q) h
-- REPORTS
end SK
end
end
#check SK.averaged_dyad_mem
#print axioms SK.averaged_dyad_mem
#check SK.dyad_fubini
#print axioms SK.dyad_fubini
#check SK.diagonal_pointwise_ae
#print axioms SK.diagonal_pointwise_ae
#check SK.sampled_two_time
#print axioms SK.sampled_two_time
