module
public import IUPrintedEntropyWordLowerStock
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped BigOperators
open MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

instance fixedWordMeasure_isProbability (n : ℕ) : IsProbabilityMeasure (fixedWordMeasure π n) := by
  unfold fixedWordMeasure
  infer_instance

def wordSum {n : ℕ} (f : X → ℝ) (x : Fin n → X) : ℝ := ∑ i, f (x i)

theorem wordSum_measurable {n : ℕ} {f : X→ℝ} (hf : Measurable f) :
    Measurable (wordSum (n:=n) f) := by
  unfold wordSum
  fun_prop

theorem fixedWordMeasure_eval_preserving {n : ℕ} (i : Fin n) :
    MeasurePreserving (fun x : Fin n→X => x i) (fixedWordMeasure π n) π :=
  measurePreserving_eval (fun _ : Fin n => π) i

theorem wordIntegral_eval {n : ℕ} (i : Fin n) {f : X→ℝ} (hf : Measurable f) :
    (∫ x : Fin n→X, f (x i) ∂fixedWordMeasure π n) = ∫ a, f a ∂π := by
  conv_rhs => rw [← (fixedWordMeasure_eval_preserving π i).map_eq]
  exact (integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm

theorem wordIntegral_product_distinct {n : ℕ} {i j : Fin n} (hij : i≠j)
    (f : X→ℝ) {g : X→ℝ} (hg : Measurable g) :
    (∫ x : Fin n→X, f (x i)*g (x j) ∂fixedWordMeasure π n) =
      (∫ a, f a ∂π)*(∫ a, g a ∂π) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i
      have he : MeasurePreserving e (fixedWordMeasure π (n+1)) (π.prod (fixedWordMeasure π n)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => π) i
      calc
        _ = ∫ z : X × (Fin n→X), f z.1*g (z.2 k) ∂π.prod (fixedWordMeasure π n) :=
          he.integral_comp' (fun z => f z.1*g (z.2 k))
        _ = _ := (integral_prod_mul (μ:=π) (ν:=fixedWordMeasure π n) f (fun y => g (y k))).trans
          (congrArg ((∫ a, f a ∂π)*·) (wordIntegral_eval π k hg))

theorem wordIntegral_sum {n : ℕ} {f : X→ℝ} (hf : Measurable f) (hi : Integrable f π) :
    ∫ x : Fin n→X, wordSum f x ∂fixedWordMeasure π n = (n:ℝ)*(∫ a, f a ∂π) := by
  unfold wordSum
  have hInt (i : Fin n) : Integrable (fun x : Fin n→X => f (x i)) (fixedWordMeasure π n) :=
    (fixedWordMeasure_eval_preserving π i).integrable_comp_of_integrable hi
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp only [wordIntegral_eval π _ hf,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem wordIntegral_sumSquare_centered {n : ℕ} {f : X→ℝ} (hf : Measurable f)
    (hzero : ∫ a, f a ∂π = 0) (R : ℝ) (hR : 0 ≤ R) (hb : ∀ a, |f a| ≤ R) :
    ∫ x : Fin n→X, (wordSum f x)^2 ∂fixedWordMeasure π n = (n:ℝ)*(∫ a, (f a)^2 ∂π) := by
  have hprod (i j : Fin n) :
      Integrable (fun x : Fin n→X => f (x i)*f (x j)) (fixedWordMeasure π n) := by
    have hm : Measurable (fun x : Fin n→X => f (x i)*f (x j)) := by fun_prop
    exact Integrable.of_bound hm.aestronglyMeasurable (R*R) <| Filter.Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hR
  have expand (x : Fin n→X) :
      (wordSum f x)^2 = ∑ i : Fin n, ∑ j : Fin n, f (x i)*f (x j) := by
    simp only [wordSum,pow_two,Finset.sum_mul_sum]
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _=>hprod i j))]
  have inner (i : Fin n) :
      (∫ x : Fin n→X, ∑ j : Fin n,f (x i)*f (x j) ∂fixedWordMeasure π n) = ∫ a, (f a)^2 ∂π := by
    rw [integral_finsetSum _ (fun j _ => hprod i j)]
    rw [Finset.sum_eq_single i]
    · simpa only [pow_two] using wordIntegral_eval π i (f:=fun a=>f a*f a) (hf.mul hf)
    · intro j _ hji
      rw [wordIntegral_product_distinct π hji.symm f hf,hzero,mul_zero]
    · simp
  simp only [inner,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.wordIntegral_sumSquare_centered
