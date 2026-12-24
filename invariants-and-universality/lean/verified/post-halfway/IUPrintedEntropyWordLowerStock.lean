module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators
open Set MeasureTheory
noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Finite-coordinate Tonelli factorization for the actual product measure,
including zero coordinates and unequal finite coordinate restrictions. -/
theorem lintegral_wordProd_factor {n : ℕ} (μ : Fin n → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → X, ∏ i : Fin n, f i (x i) ∂Measure.pi μ) =
      ∏ i : Fin n, ∫⁻ a, f i a ∂(μ i) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      let i : Fin (n+1) := 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i
      let g : (Fin n → X) → ℝ≥0∞ := fun x => ∏ j : Fin n, f (i.succAbove j) (x j)
      let μ' := fun j : Fin n => μ (i.succAbove j)
      have hg : Measurable g := by
        exact Finset.measurable_prod _ fun j _ => (hf (i.succAbove j)).comp (measurable_pi_apply j)
      have he : MeasurePreserving e (Measure.pi μ) ((μ i).prod (Measure.pi μ')) :=
        measurePreserving_piFinSuccAbove μ i
      calc
        _ = ∫⁻ x : X × (Fin n → X), f i x.1 * g x.2 ∂((μ i).prod (Measure.pi μ')) := by
          rw [← he.lintegral_comp_emb e.measurableEmbedding]
          congr 1
          funext x
          exact Fin.prod_univ_succAbove (fun k => f k (x k)) i
        _ = (∫⁻ x, f i x ∂μ i) * ∫⁻ x, g x ∂Measure.pi μ' :=
          lintegral_prod_mul (hf i).aemeasurable hg.aemeasurable
        _ = _ := by
          rw [ih μ' (fun j => f (i.succAbove j)) (fun j => hf (i.succAbove j))]
          exact (Fin.prod_univ_succAbove (fun k => ∫⁻ x, f k x ∂μ k) i).symm

def coordinateWordBox {n : ℕ} (J : Fin n → Set X) : Set (Fin n → X) :=
  Set.univ.pi J

def fixedWordMeasure (π : Measure X) (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi (fun _ => π)

def wordWeight {n : ℕ} (w : X → ℝ≥0∞) (x : Fin n → X) : ℝ≥0∞ :=
  ∏ i, w (x i)

/-- The certificate budget on each literal allowed box, not a coupling
on a model finite space. -/
theorem wordBox_reciprocal_budget {n : ℕ} (π : Measure X) [IsFiniteMeasure π]
    (w : X → ℝ≥0∞) (hw : Measurable w) (J : Fin n → Set X)
    (hJ : ∀ i, ∫⁻ a in J i, w a ∂π ≤ 1) :
    ∫⁻ x in coordinateWordBox J, wordWeight w x ∂fixedWordMeasure π n ≤ 1 := by
  rw [fixedWordMeasure,coordinateWordBox,Measure.restrict_pi_pi]
  change (∫⁻ x, ∏ i : Fin n, w (x i) ∂Measure.pi (fun i : Fin n => π.restrict (J i))) ≤ 1
  rw [lintegral_wordProd_factor _ _ (fun _ => hw)]
  exact Finset.prod_le_one (fun i _ => hJ i)

/-- Any cover by finitely many allowed boxes can spend at most its literal
number of boxes on a high-word-weight event, before any limiting step. -/
theorem highWordWeight_finiteCover_bound {n : ℕ} (π : Measure X) [IsFiniteMeasure π]
    (w : X → ℝ≥0∞) (hw : Measurable w) {ι : Type*} (s : Finset ι)
    (J : ι → Fin n → Set X) (hJ : ∀ k ∈ s, ∀ i, ∫⁻ a in J k i, w a ∂π ≤ 1)
    (t : ℝ≥0∞) :
    t * (fixedWordMeasure π n) ({x | t ≤ wordWeight w x} ∩ ⋃ k ∈ s, coordinateWordBox (J k)) ≤
      (s.card : ℝ≥0∞) := by
  let T : Set (Fin n → X) := {x | t ≤ wordWeight w x}
  let ν := fixedWordMeasure π n
  have hBox (k : ι) (hk : k ∈ s) : t * ν (T ∩ coordinateWordBox (J k)) ≤ 1 := by
    let B := coordinateWordBox (J k)
    have hm : ∀ᵐ x ∂ν.restrict (T ∩ B), t ≤ wordWeight w x := by
      have hMeas : MeasurableSet T := by
        have : Measurable (wordWeight w : (Fin n→X) → ℝ≥0∞) := by
          unfold wordWeight
          fun_prop
        exact measurableSet_le measurable_const this
      have hβ : ∀ᵐ x ∂ν.restrict T, x ∈ T := ae_restrict_mem hMeas
      exact ae_mono (Measure.restrict_mono (inter_subset_left) le_rfl) hβ
    calc
      t * ν (T ∩ B) = ∫⁻ _ in T ∩ B, t ∂ν := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in T ∩ B, wordWeight w x ∂ν := lintegral_mono_ae hm
      _ ≤ ∫⁻ x in B, wordWeight w x ∂ν := lintegral_mono' (Measure.restrict_mono inter_subset_right le_rfl) le_rfl
      _ ≤ 1 := wordBox_reciprocal_budget π w hw (J k) (hJ k hk)
  change t * ν (T ∩ ⋃ k ∈ s, coordinateWordBox (J k)) ≤ _
  rw [inter_iUnion,show (⋃ k, T ∩ ⋃ _ : k∈s, coordinateWordBox (J k)) =
    ⋃ k ∈ s, T ∩ coordinateWordBox (J k) by simp only [inter_iUnion]]
  calc
    _ ≤ t * ∑ k ∈ s, ν (T ∩ coordinateWordBox (J k)) :=
      mul_le_mul' le_rfl (measure_biUnion_finset_le _ _)
    _ = ∑ k ∈ s, t * ν (T ∩ coordinateWordBox (J k)) := Finset.mul_sum _ _ _
    _ ≤ ∑ _ ∈ s, (1 : ℝ≥0∞) := Finset.sum_le_sum hBox
    _ = _ := by simp

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.wordBox_reciprocal_budget
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.highWordWeight_finiteCover_bound
