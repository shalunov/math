import Solution.Polynomial
import Solution.SampleOrder

/-! ## Theorem 2 with the canonical ordering of the ground set
The learner receives the sample alone. The two nested expectations below
are probabilities of success. Both draws use the same law. -/
noncomputable section
open Finset
namespace Cube
open Stat Fit Fit.Bounded
variable {n m : ℕ} {ε η : ℝ}

private theorem success {V : Type} [Fintype V] [DecidableEq V]
    (μ : Law (Finset V)) (f : Finset V → ℝ)
    (g : (Fin m → Finset V) → Finset V → ℝ)
    (h : ((μ.iid m).mean fun A => bit (ε < μ.mass (outside f (g A) (kappa V)))) ≤ η) :
    1 - η ≤ (μ.iid m).mean fun A => bit (1 - ε ≤ μ.mean fun T =>
        bit (g A T ≤ f T ∧ f T ≤ 121 * kappa V * g A T)) := by
  refine le_trans (sub_le_sub_left h 1) ?_
  rw [← (μ.iid m).const 1, ← Law.sub]
  apply Law.mono
  intro A
  by_cases hb : ε < μ.mass (outside f (g A) (kappa V))
  · rw [yes hb,sub_self]
    exact bit_nn _
  rw [no hb,sub_zero]
  have key : 1 - ε ≤ μ.mean fun T => bit (g A T ≤ f T ∧ f T ≤ 121 * kappa V * g A T) := by
    refine le_trans (sub_le_sub_left (le_of_not_gt hb) 1) ?_
    rw [← μ.const 1,Law.mass,← Law.sub]
    apply μ.mono
    intro T
    simp only [outside,mem_event]
    by_cases good : g A T ≤ f T ∧ f T ≤ 121 * kappa V * g A T
    · rw [yes good,no (not_not.mpr good),sub_zero]
    · rw [no good,yes good,sub_self]
  rw [Law.const]
  exact (yes key).ge

private theorem threshold_fin (hm : enough n ε η ≤ m) :
    samples (Fintype.card (Fin n)) ε η (repetitions ε) ≤ (m:ℝ) := by
  rw [Fintype.card_fin]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)

/-- Arbitrary real labels. The atom list represents the fitted coverage
    on every query. The probability bound uses its rescaled evaluator. -/
theorem theorem_two (hn : 0 < n) {f : Finset (Fin n) → ℝ} (hf : Target f)
    (μ : Law (Finset (Fin n))) (ep : 0 < ε) (e1 : ε < 1) (up : 0 < η) (u1 : η < 1)
    (hm : enough n ε η ≤ m) :
    let vs := List.finRange n
    Poly3 (fun _ n m => timeMax n m) ∧
    (enough n ε η : ℝ) ≤ 3000000000 * (n * (Real.log (2/ε))^2 + Real.log (1/η)) / ε ∧
    (∀ r (A : Fin r → Finset (Fin n)), let s := observations f A
      ∃ w, fits f (kappa (Fin n)) A w ∧ ∀ T, evalAtoms (sparse vs s) T = coverage w T) ∧
    (∀ r (s : Sample (Fin n) r), work vs s ≤ timeMax n r ∧
       (sparse vs s).length ≤ r * callsMax n r) ∧
    1 - η ≤ (μ.iid m).mean fun A =>
      let g := sparsePredict (sparse vs (observations f A))
      bit (1 - ε ≤ μ.mean fun T => bit (g T ≤ f T ∧ f T ≤ 121 * kappa (Fin n) * g T)) := by
  have h : 0 < Fintype.card (Fin n) := by simpa using hn
  have nv := List.nodup_finRange n
  refine ⟨polyTime,sample_order hn ep e1 up u1,?_,?_,?_⟩
  · intro r A
    have fit := Bounded.sample_fit nv List.mem_finRange h hf A
    exact ⟨_,⟨fit.1,fit.2.1⟩,fit.2.2.1⟩
  · intro r s
    simpa only [Fintype.card_fin] using (exact_real_time nv s).2
  · exact success μ f _ (real_learner nv List.mem_finRange h hf μ ep e1 up u1
      (repetitions_spec ε).2.1 (threshold_fin hm)).2

/-- Rational sample labels. The bound depends only on n and the total
    encoded sample size. The executable predictor uses rational operations. -/
theorem theorem_two_rat (hn : 0 < n) {u : Finset (Fin n) → ℚ}
    (hf : Target (fun T => (u T:ℝ))) (μ : Law (Finset (Fin n)))
    (ep : 0 < ε) (e1 : ε < 1) (up : 0 < η) (u1 : η < 1) (hm : enough n ε η ≤ m) :
    let vs := List.finRange n
    Poly3 Rational.bitMax ∧
    (∀ r (s : Rational.Sample (Fin n) r), let b := Rational.sampleBits s
      Rational.Widths b vs s ∧ Rational.bitWork b vs s ≤ Rational.bitMax b n b) ∧
    (∀ r (s : Rational.Sample (Fin n) r), (∀ j, (s j).2 = u (s j).1) →
      ∃ w, fits (fun T => (u T:ℝ)) (kappa (Fin n)) (fun j => (s j).1) w ∧
        ∀ T, (Rational.amount (Rational.train vs s) T:ℝ) = coverage w T) ∧
    1 - η ≤ (μ.iid m).mean fun A =>
      let g := fun T => (Rational.predict (Rational.train vs (fun j => (A j,u (A j)))) T:ℝ)
      bit (1 - ε ≤ μ.mean fun T => bit (g T ≤ u T ∧ (u T:ℝ) ≤ 121 * kappa (Fin n) * g T)) := by
  have h : 0 < Fintype.card (Fin n) := by simpa using hn
  have nv := List.nodup_finRange n
  refine ⟨polyBit,?_,?_,?_⟩
  · intro r s
    exact ⟨(Rational.encoded_time nv s).2.1,by simpa only [Fintype.card_fin] using bit_time_length nv s⟩
  · intro r s lab
    have fit := Rational.sample_fit nv List.mem_finRange h hf s (fun j => by rw [lab])
    exact ⟨_,fit.1,fit.2.1⟩
  · exact success μ (fun T => (u T:ℝ)) _ (Rational.learner nv List.mem_finRange h hf μ
      ep e1 up u1 (repetitions_spec ε).2.1 (threshold_fin hm)).2
end Cube
