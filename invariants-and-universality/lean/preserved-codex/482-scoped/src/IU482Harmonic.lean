import IU482SummableLocus
import IUPrimeExtensionBorelRanks
import HostStructures

/-!
The harmonic setoid, its exact real summability criterion and the rank calculation.
-/

namespace InvariantsUniversality.Chapter4.HighTargets

open Set PrimeExtension HomogeneousHost
open scoped ENNReal NNReal

noncomputable section

/-- Binary streams with their product topology and product measurable space. -/
abbrev StreamSpace := ℕ → Bool

/-- Costs need only be nonnegative. Finiteness is preserved by the triangle inequality. -/
def cost (w : ℕ → ℝ≥0∞) (x y : StreamSpace) (n : ℕ) : ℝ≥0∞ :=
  if x n ≠ y n then w n else 0

theorem finite_cost_equivalence (w : ℕ → ℝ≥0∞) :
    Equivalence (fun x y => (∑' n, cost w x y n) < ∞) := by
  constructor
  · intro x
    simp [cost]
  · intro x y h
    have eq : cost w y x = cost w x y := by
      funext n
      simp only [cost, ne_comm]
    rw [eq]
    exact h
  · intro x y z h k
    have tri (n : ℕ) : cost w x z n ≤ cost w x y n + cost w y z n := by
      by_cases e : x n = y n
      · simp [cost, e]
      by_cases f : x n = z n
      · simp [cost, f]
      simp only [cost, ite_eq_left e, ite_eq_left f]
      exact le_self_add
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum tri)
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨h, k⟩

/-- The literal harmonic equivalence relation on binary streams. -/
def harmonic : Setoid StreamSpace where
  r x y := (∑' n : ℕ, if x n ≠ y n then (1 : ℝ≥0∞) / (n + 1) else 0) < ∞
  iseqv := finite_cost_equivalence (fun n => 1 / (n + 1))

/-- The native statement that must be supplied by the separate classification argument. -/
def HarmonicNonclassifiable : Prop := ¬ Scott.Classifiable harmonic

/-- The natural-number indexed real series for the original pair of streams. -/
def realTerm (n : ℕ) (p : StreamSpace × StreamSpace) : ℝ :=
  if p.1 n ≠ p.2 n then 1 / (n + 1) else 0

/-- The bridge uses NNReal costs, so the real series has nonnegative terms.
The equivalence uses summability, including on the divergent side. -/
theorem harmonic_iff_summable (x y : StreamSpace) :
    harmonic.r x y ↔
      Summable (fun n : ℕ => if x n ≠ y n then (1 : ℝ) / (n + 1) else 0) := by
  let a (n : ℕ) : ℝ≥0 := if x n ≠ y n then 1 / (n + 1) else 0
  have ha (n : ℕ) : (a n : ℝ≥0∞) =
      if x n ≠ y n then (1 : ℝ≥0∞) / (n + 1) else 0 := by
    by_cases e : x n ≠ y n
    · simp only [a, ite_eq_left e, ENNReal.coe_div (Nat.cast_add_one_ne_zero n),
        ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one]
    · simp only [a, ite_eq_right e, ENNReal.coe_zero]
  have hr (n : ℕ) : (a n : ℝ) =
      if x n ≠ y n then (1 : ℝ) / (n + 1) else 0 := by
    by_cases e : x n ≠ y n <;> simp [a, e]
  change (∑' n, if x n ≠ y n then (1 : ℝ≥0∞) / (n + 1) else 0) < ∞ ↔ _
  simpa only [ha, hr, lt_top_iff_ne_top] using
    (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := a))

theorem realTerm_continuous (i : ℕ) : Continuous (realTerm i) := by
  let c (b : Bool × Bool) : ℝ := if b.1 ≠ b.2 then 1 / (i + 1) else 0
  exact (continuous_of_discreteTopology (f := c)).comp
    (f := fun p : StreamSpace × StreamSpace => (p.1 i, p.2 i))
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

theorem realTerm_nonneg (i : ℕ) (p : StreamSpace × StreamSpace) : 0 ≤ realTerm i p := by
  unfold realTerm
  split
  · exact div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg _) zero_le_one)
  · exact le_rfl

/-- Apply the general closed partial-sum test to the real series. -/
theorem harmonic_fsigma :
    ∃ C : ℕ → Set (StreamSpace × StreamSpace), (∀ m, IsClosed (C m)) ∧
      {p | harmonic.r p.1 p.2} = ⋃ m, C m := by
  have eq : {p : StreamSpace × StreamSpace | harmonic.r p.1 p.2} =
      {p | Summable fun n => realTerm n p} := Set.ext fun p => harmonic_iff_summable p.1 p.2
  rw [eq]
  exact (closedPartialSums realTerm realTerm_continuous realTerm_nonneg).fsigma

theorem harmonic_sigma_two :
    PrimeSigma 2 {p : StreamSpace × StreamSpace | harmonic.r p.1 p.2} := by
  obtain ⟨C, closed, eq⟩ := harmonic_fsigma
  rw [eq]
  have h := PrimeSigma.countableUnion 2 (fun _ => 1) (fun i => (C i)ᶜ)
    (fun _ => le_rfl) (fun _ => one_lt_two) (fun i => PrimePi.rankOne.mpr (closed i))
  simpa only [compl_compl] using h

theorem harmonic_pi_three :
    PrimePi 3 {p : StreamSpace × StreamSpace | harmonic.r p.1 p.2} := by
  exact PrimeSigma.complement_succ (one_lt_two.le) harmonic_sigma_two

theorem harmonic_borel :
    MeasurableSet {p : StreamSpace × StreamSpace | harmonic.r p.1 p.2} :=
  harmonic_pi_three.measurableSet

end
end InvariantsUniversality.Chapter4.HighTargets
