module
public import SKMPenaltyLimit
public import SKOriginalStrictScalarTop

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

def lawSupport (α : Measure ↥Band) : Set ℝ :=
  Subtype.val '' α.support

theorem support_compact (α : Measure ↥Band) : IsCompact (lawSupport α) :=
  Measure.isClosed_support.isCompact.image continuous_subtype_val

theorem support_unit (a : AdmissibleTop hb D α z) :
    lawSupport α ⊆ Set.Icc (0:ℝ) 1 := by
  rintro _ ⟨u,h,rfl⟩
  exact ⟨(a.2.1 u h).1,u.property.2⟩

theorem support_top (a : AdmissibleTop hb D α z) : z.val ∈ lawSupport α :=
  ⟨z,a.1,rfl⟩

theorem support_bottom_zero (_a : AdmissibleTop hb D α z)
    (h : lawSupport α ∩ Set.Iio z.val = ∅) (p : 0 < z.val) :
    α.real {y : ↥Band | y.val ≤ 0} = 0 := by
  have he : α {y : ↥Band | y.val ≤ 0} = 0 := by
    apply measure_mono_null (t:=α.supportᶜ) _ Measure.measure_compl_support
    intro y hy e
    have : y.val ∈ lawSupport α ∩ Set.Iio z.val :=
      ⟨⟨y,e,rfl⟩,lt_of_le_of_lt hy p⟩
    rw [h] at this
    exact this
  simp [measureReal_def,he]

theorem printed_terminal_eq (Γ β : ℝ) (X : Kern) (q : ℝ) :
    terminalLog Γ β X q = printedScalarTerminal Γ β X q := by
  funext y
  unfold printedScalarTerminal terminalValue terminalMass terminalLog expoZ localMark
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  congr 1
  push_cast
  ring

theorem printed_response_eq (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) :
    deriv (terminalLog Γ β X q) = printedTerminalMean Γ β X q := by
  rw [printed_terminal_eq]
  exact funext fun y => (scalar_terminal_actual_mean hg hb X q y).deriv

theorem physical_terminal_slope (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) :
    HasDerivAt (fun h => deriv (terminalLog Γ β X q) (β*h))
      (β * deriv (printedTerminalMean Γ β X q) (β*y)) y := by
  rw [printed_response_eq hg hb, mul_comm β (deriv _ _)]
  simpa [Function.comp_def] using (original_terminal_mean_derivative hg hb X q (β*y)).comp y
    ((hasDerivAt_id' y).const_mul β)

-- REPORTS
end SK
end
end
#check SK.support_compact
#print axioms SK.support_compact
#check SK.support_unit
#print axioms SK.support_unit
#check SK.support_top
#print axioms SK.support_top
#check SK.support_bottom_zero
#print axioms SK.support_bottom_zero
#check SK.printed_terminal_eq
#print axioms SK.printed_terminal_eq
#check SK.printed_response_eq
#print axioms SK.printed_response_eq
#check SK.physical_terminal_slope
#print axioms SK.physical_terminal_slope
