module
public import SKMGapClock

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

theorem moment_contact (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (h : HeatFlow Γ β X α z.val g η)
    (hc : ∀ t ∈ lawSupport α, IsMinOn (scalarPotential (momentAt g η)) (Set.Icc (0:ℝ) 1) t)
    (t : ℝ) (ht : t ∈ lawSupport α) : t < 1 ∧ momentAt g η t = t := by
  have u := moment_terminal hg hb h (t:=1) ⟨z.property.2,le_rfl⟩
  exact contact_minimum h.regular (moment_start h).ge
    (u.trans_lt (printed_terminal_S_one hg hb X (η 1).toMeasure)) (support_unit a ht) (hc _ ht)

theorem selected_last_gap [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (h : HeatFlow Γ β X α z.val g η)
    (hc : ∀ t ∈ lawSupport α, IsMinOn (scalarPotential (momentAt g η)) (Set.Icc (0:ℝ) 1) t)
    (r : ℝ) (hr : 0 ≤ r) (hrq : r < z.val)
    (e : r ∈ lawSupport α ∨ (r=0 ∧ lawSupport α ∩ Set.Iio z.val = ∅))
    (j : ∀ y ∈ Set.Ioo r z.val, y ∉ lawSupport α) :
    Nonempty (OriginalLastGapData Γ β X (momentAt g η) (lawSupport α) r z.val) := by
  have ht : r ∈ Set.Ico 0 z.val := ⟨hr,hrq⟩
  have b := heat_variance hg hb h z.property.2 ht j
  have w := moment_contact hg hb a h hc
  refine ⟨{ start := (η r).toMeasure
            start_prob := inferInstance
            mass := lawMass α r
            mass_nonneg := measureReal_nonneg
            artificial_mass := ?_
            slope_l2 := gap_slope_l2 hg hb h z.property.2 ht j
            var_integrable := b.1
            variance_contact_difference := b.2.trans ?_
            earlier_derivative := fun _ => gap_clock hg hb h z.property.2 ht j }⟩
  · intro n
    obtain ⟨rfl,h0⟩ := e.resolve_left n
    exact support_bottom_zero a h0 hrq
  rw [(w _ (support_top a)).2]
  rcases e with v|⟨rfl,_⟩
  · rw [(w _ v).2]
  rw [moment_start h]

theorem selected_strict_zero [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (a : AdmissibleTop hb D α z) (h : HeatFlow Γ β X α z.val g η)
    (hc : ∀ t ∈ lawSupport α, IsMinOn (scalarPotential (momentAt g η)) (Set.Icc (0:ℝ) 1) t)
    {U : ℝ} (u : 0 ≤ U) (w : U < 1)
    (slope : ∀ y, β * deriv (printedTerminalMean Γ β X z.val) y ≤ U) :
    z.val = 0 :=
  original_strict_scalar_top_zero hg hb X h.regular (moment_start h).ge
    (support_compact α).isClosed (support_unit a) hc (support_top a) u w slope
    (η z.val).toMeasure (η 1).toMeasure (moment_terminal hg hb h ⟨z.property.2,le_rfl⟩)
    (fun _ => terminal_clock hg hb a h) (selected_last_gap hg hb a h hc)

-- REPORTS
end SK
end
end
#check SK.moment_contact
#print axioms SK.moment_contact
#check SK.selected_last_gap
#print axioms SK.selected_last_gap
#check SK.selected_strict_zero
#print axioms SK.selected_strict_zero
