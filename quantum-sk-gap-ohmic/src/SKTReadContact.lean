module
public import SKTSelectedRead

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open ScalarCascade

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape} {S : ℝ → ℝ}

theorem selected_read_contact (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (hS : Continuous S)
    (r : ∀ u : ↥Band, 0 ≤ u.val → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ k in atTop,
      ∀ x ∈ Set.Ico (0:ℝ) δ, lineRate Γ β (shiftedMark (β^2/4) 0 D) (overlapMarginal ρ) u k x
        ≤ clockPair β (overlapMarginal ρ) S u + ε) :
    ∀ t ∈ lawSupport (overlapMarginal ρ), IsMinOn (scalarPotential S) (Set.Icc (0:ℝ) 1) t := by
  apply support_contact hS a
  intro t ht
  let u : ↥Band := ⟨t,by linarith [ht.1],ht.2⟩
  have g : β^2/4*(secondMass ρ - u.val^2) ≤ clockPair β (overlapMarginal ρ) S u := by
    by_contra! j
    let ε := (β^2/4*(secondMass ρ - u.val^2) - clockPair β (overlapMarginal ρ) S u)/3
    have h : 0 < ε := div_pos (sub_pos.mpr j) (by norm_num)
    obtain ⟨δ,p,o⟩ := r u ht.1 ε h
    obtain ⟨_,b,x,hx,i⟩ := (o.and_eventually (selected_probe_rate hg hb e d s a u ht.1 p h)).exists
    have m := b x hx
    unfold ε at i m
    linarith only [i,m,j]
  have pos : ∀ᵐ y ∂overlapMarginal ρ, 0 ≤ y.val := by
    filter_upwards [Measure.support_mem_ae] with y h
    exact (a.2.1 y h).1
  have j := transport_cost (u:=u) pos hS ht.1
  change (∫ y, scalarPotential S y.val ∂overlapMarginal ρ) ≤ scalarPotential S u.val
  apply sub_nonneg.mp
  rw [← j]
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < β^2/2)
  unfold secondMass clockPair at g
  linarith only [g]

-- REPORTS
end SK
end
end
#check SK.selected_read_contact
#print axioms SK.selected_read_contact
