module
public import SKMLastGap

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

def CurrentComparison (Γ β : ℝ) (X : Kern) (q : ℝ) :=
  ∃ χ d b aR : ℝ, 0 ≤ χ ∧ χ < 1 ∧ 0 ≤ d ∧ 0 ≤ b ∧ aR ≤ 1 ∧ χ*b < (1-χ)^2 ∧
    d ≤ χ*aR*(d+b) ∧ ∀ H : ℝ,
      let u := deriv (fun h => deriv (terminalLog Γ β X q) (β*h)) H
      u ≤ χ + χ*(d+b)*u

theorem selected_current_zero [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (h : HeatFlow Γ β X α z.val g η)
    (hc : ∀ t ∈ lawSupport α, IsMinOn (scalarPotential (momentAt g η)) (Set.Icc (0:ℝ) 1) t)
    (e : CurrentComparison Γ β X z.val) :
    z.val = 0 := by
  obtain ⟨χ,d,b,aR,c0,c1,hd,hb0,ha,hs,hf,hp⟩ := e
  refine original_strict_scalar_top_from_integrated_currents hg hb X h.regular (moment_start h).ge
    (support_compact α).isClosed (support_unit a) hc (support_top a) c0 c1 hd hb0 ha hs hf ?_
    (η z.val).toMeasure (η 1).toMeasure (moment_terminal hg hb h ⟨z.property.2,le_rfl⟩)
    (fun _ => terminal_clock hg hb a h) (selected_last_gap hg hb a h hc)
  intro y
  have j := hp (y/β)
  rw [(physical_terminal_slope hg hb X z.val _).deriv,mul_div_cancel₀ _ hb.ne'] at j
  exact j

theorem selected_small_beta_top [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (h : HeatFlow Γ β X α z.val g η)
    (hc : ∀ t ∈ lawSupport α, IsMinOn (scalarPotential (momentAt g η)) (Set.Icc (0:ℝ) 1) t)
    (p : β < 1) :
    z.val = 0 := by
  apply selected_strict_zero hg hb a h hc hb.le p
  intro y
  have w := h.curvature _ (support_unit a (support_top a)) y
  rw [h.tail _ ⟨le_rfl,z.property.2⟩,printed_response_eq hg hb] at w
  exact mul_le_of_le_one_right hb.le (le_trans (le_abs_self _) w)

theorem tested_exclusion (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    let X := shiftedMark (β^2/4) 0 D
    ScalarUpper Γ β X →
    (∀ N v ρ z, SelectedArray Γ β γ X N v ρ →
      AdmissibleTop hb D (overlapMarginal ρ) z → 0 < z.val →
      ∃ g η, HeatFlow Γ β X (overlapMarginal ρ) z.val g η ∧
        PointVariation Γ β X (overlapMarginal ρ) (momentAt g η) ∧
        (CurrentComparison Γ β X z.val ∨ β < 1 ∨
          ∃ U : ℝ, 0 ≤ U ∧ U < 1 ∧ ∀ y, β * deriv (printedTerminalMean Γ β X z.val) y ≤ U)) →
    matchedRowTest Γ β γ D := by
  intro X u H
  rcases matched_alternative hg hb h d with p|⟨N,v,ρ,z,L,s,a,p,_,_,w,f,_⟩
  · exact p
  obtain ⟨g,η,b,t,c⟩ := H N v ρ z s a p
  have j := selected_contact hg hb s a w f u b.regular t
  exfalso
  apply p.ne'
  rcases c with e|e|⟨_,e,l,m⟩
  · exact selected_current_zero hg hb a b j e
  · exact selected_small_beta_top hg hb a b j e
  exact selected_strict_zero hg hb a b j e l m

-- REPORTS
end SK
end
end
#check SK.selected_current_zero
#print axioms SK.selected_current_zero
#check SK.selected_small_beta_top
#print axioms SK.selected_small_beta_top
#check SK.tested_exclusion
#print axioms SK.tested_exclusion
