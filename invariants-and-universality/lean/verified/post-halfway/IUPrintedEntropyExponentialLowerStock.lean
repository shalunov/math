module
public import IUPrintedEntropyWordWeakLawStock
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology
open MeasureTheory Set Filter
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

def expScoreWeight (f : X→ℝ) (a : X) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (f a))

omit [MeasurableSpace X] in
theorem wordExpWeight_eq {n : ℕ} (f : X→ℝ) (x : Fin n→X) :
    wordWeight (expScoreWeight f) x = ENNReal.ofReal (Real.exp (wordSum f x)) := by
  unfold wordWeight wordSum expScoreWeight
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),Real.exp_sum]

/-- Quantitative exponential lower cover budget for any exact reciprocal
certificate with integrable cost; δ is the typical-word tolerance. -/
theorem eventual_coverCard_ge_expScore {f : X→ℝ}
    (hf : Measurable f) (hi : Integrable f π) (h0 : ∀ x, 0≤f x)
    {β δ : ℝ} (hβ : 0<β) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ J : Fin k→Fin n→Set X,
      (∀ j i, ∫⁻ a in J j i, expScoreWeight f a ∂π ≤ 1) →
      ENNReal.ofReal β ≤ (fixedWordMeasure π n) (⋃ j, coordinateWordBox (J j)) →
      (β/2)*Real.exp ((n:ℝ)*((∫ x, f x ∂π)-δ)) ≤ (k:ℝ) := by
  let c : ℝ := β/2
  have hc : 0<c := by dsimp [c]; positivity
  let m := ∫ x, f x ∂π
  filter_upwards [wordMean_bad_event_of_integrable_nonneg π hf hi h0 hδ hc,
    eventually_gt_atTop (0:ℕ)] with n hBad hn
  intro k J hJ hCover
  let ν := fixedWordMeasure π n
  let C := ⋃ j, coordinateWordBox (J j)
  let B : Set (Fin n→X) := {x | δ ≤ |wordMean f x-m|}
  let t := ENNReal.ofReal (Real.exp ((n:ℝ)*(m-δ)))
  let T : Set (Fin n→X) := {x | t ≤ wordWeight (expScoreWeight f) x}
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hSub : C ⊆ (T∩C)∪B := by
    intro x hx
    by_cases h : x∈B
    · exact Or.inr h
    · left
      refine ⟨?_,hx⟩
      change t ≤ wordWeight (expScoreWeight f) x
      rw [wordExpWeight_eq]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h' : |wordMean f x-m| < δ := lt_of_not_ge h
      have hh := (abs_lt.mp h').1
      have he : (n:ℝ)*(m-δ) ≤ wordSum f x := by
        rw [mul_comm]
        apply (le_div_iff₀ hnR).mp
        change m-δ ≤ wordMean f x
        linarith
      exact he
  have hMass : ENNReal.ofReal c ≤ ν (T∩C) := by
    by_contra! h
    have hle : ENNReal.ofReal β ≤ ν (T∩C)+ν B :=
      hCover.trans ((measure_mono hSub).trans (measure_union_le _ _))
    have hr := ENNReal.add_lt_add h hBad
    rw [← ENNReal.ofReal_add hc.le hc.le,show c+c=β by dsimp [c]; ring] at hr
    exact (not_lt_of_ge hle) hr
  have hBudget : t*ν (T∩C) ≤ (k:ℝ≥0∞) := by
    have hW : Measurable (expScoreWeight f) := (Real.measurable_exp.comp hf).ennreal_ofReal
    simpa only [ν,T,C,Finset.mem_univ,iUnion_true,Finset.card_univ,Fintype.card_fin] using
      highWordWeight_finiteCover_bound π (expScoreWeight f) hW Finset.univ J (fun j _ i => hJ j i) t
  have hFinal := (mul_le_mul' (le_refl t) hMass).trans hBudget
  change ENNReal.ofReal (Real.exp ((n:ℝ)*(m-δ)))*ENNReal.ofReal c ≤ _ at hFinal
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_natCast k] at hFinal
  have hReal := (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg k)).mp hFinal
  simpa only [mul_comm] using hReal

/-- Literal reciprocal form of the lower bound in the printed proof. -/
theorem eventual_coverCard_ge_reciprocal {b : X→ℝ}
    (hb : Measurable b) (hp : ∀ x, 0<b x) (h₁ : ∀ x, b x≤1)
    (hi : Integrable (fun x=> -Real.log (b x)) π) {β δ : ℝ} (hβ : 0<β) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ J : Fin k→Fin n→Set X,
      (∀ j i, ∫⁻ a in J j i, ENNReal.ofReal ((b a)⁻¹) ∂π ≤ 1) →
      ENNReal.ofReal β ≤ (fixedWordMeasure π n) (⋃ j, coordinateWordBox (J j)) →
      (β/2)*Real.exp ((n:ℝ)*((∫ x, -Real.log (b x) ∂π)-δ)) ≤ (k:ℝ) := by
  have hEq : expScoreWeight (fun x => -Real.log (b x)) = fun x => ENNReal.ofReal ((b x)⁻¹) := by
    funext x
    change ENNReal.ofReal (Real.exp (-Real.log (b x))) = ENNReal.ofReal ((b x)⁻¹)
    rw [Real.exp_neg,Real.exp_log (hp x)]
  simpa only [hEq] using eventual_coverCard_ge_expScore π (f:=fun x=> -Real.log (b x))
    (Real.measurable_log.comp hb).neg hi
    (fun x=>neg_nonneg.mpr (Real.log_nonpos (hp x).le (h₁ x))) hβ hδ

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.eventual_coverCard_ge_reciprocal
