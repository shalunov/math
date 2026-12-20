module
public import SKMPenaltyContact

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

variable {g : ℝ → ℝ → ℝ} {η : ℝ → ProbabilityMeasure ℝ} {r₀ : ℝ}

theorem trial_point_contact (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (w : ScalarValue Γ hb D X (overlapMarginal ρ) L)
    (f : L ≤ physicalF Γ β X)
    (b : ∀ u : ↥Band, 0 ≤ u.val → ∀ e ∈ Set.Icc (0:ℝ) 1,
      ∀ k, TrialApproximation Γ β X (pointMove (overlapMarginal ρ) u e) k)
    (hS : Continuous S) (tv : TransportVariation Γ β X (overlapMarginal ρ) S) :
    ∀ t ∈ lawSupport (overlapMarginal ρ),
      IsMinOn (scalarPotential S) (Set.Icc (0:ℝ) 1) t := by
  apply support_contact hS a
  intro t ht
  let u : ↥Band := ⟨t,by linarith [ht.1],ht.2⟩
  obtain ⟨P,hP,hD⟩ := price_transport a hS tv u ht.1
  have j : IsMinOn P (Set.Icc (0:ℝ) 1) 0 := by
    have c := hP 0 (by simp)
    rw [move_start] at c
    intro e he
    exact (tendsto_nhds_unique c (price_mesh_limit hg hb s a w)).le.trans (f.trans
      (ge_of_tendsto (hP e he) (Eventually.of_forall
        fun k => upper_of_trials hg hb (b u ht.1 e he k))))
  have e : (1:ℝ)-0 ∈ posTangentConeAt (Set.Icc (0:ℝ) 1) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc zero_le_one])
  have r := j.localize.hasFDerivWithinAt_nonneg hD.hasFDerivWithinAt e
  change 0 ≤ ((1:ℝ)-0) * (β^2/2 * (scalarPotential S u.val -
    ∫ y, scalarPotential S y.val ∂overlapMarginal ρ)) at r
  simp only [sub_zero,one_mul] at r
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right r (by positivity))

theorem selected_price_test (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    let X := shiftedMark (β^2/4) 0 D
    SelectedArray Γ β γ X N v ρ → AdmissibleTop hb D (overlapMarginal ρ) z →
    (0 < z.val →
      (∀ u : ↥Band, 0 ≤ u.val → ∀ t ∈ Set.Icc (0:ℝ) 1,
        ∀ k, TrialApproximation Γ β X (pointMove (overlapMarginal ρ) u t) k) ∧
      ∃ g η, HeatFlow Γ β X (overlapMarginal ρ) z.val g η ∧
        TransportVariation Γ β X (overlapMarginal ρ) (momentAt g η) ∧
        (CurrentComparison Γ β X z.val ∨ β < 1 ∨
          ∃ U : ℝ, 0 ≤ U ∧ U < 1 ∧ ∀ y, β * deriv (printedTerminalMean Γ β X z.val) y ≤ U)) →
    matchedRowTest Γ β γ D ∧
    ∀ u : ℝ, 0 < u → Tendsto (fun i => (powerLaw (N i)).real
      (excludedDraws Γ β γ X (N i) u (v i))) atTop (𝓝 0) := by
  intro X s a h
  apply top_row_limit hg hb e d s a
  rcases (a.2.1 z a.1).1.eq_or_lt with hz|hz
  · exact hz.symm
  obtain ⟨b,g,η,H,V,C⟩ := h hz
  obtain ⟨L,_,w,f⟩ := actual_increment_limit hg hb e d s
  have p := trial_point_contact hg hb s a w f b H.regular V
  rcases C with j|j|⟨_,j,y,u⟩
  · exact selected_current_zero hg hb a H p j
  · exact selected_small_beta_top hg hb a H p j
  exact selected_strict_zero hg hb a H p j y u

-- REPORTS
end SK
end
end
#check SK.trial_point_contact
#print axioms SK.trial_point_contact
#check SK.selected_price_test
#print axioms SK.selected_price_test
