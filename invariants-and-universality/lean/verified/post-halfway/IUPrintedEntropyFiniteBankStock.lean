module
public import IUPrintedEntropyL1ClosedHullStock
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical
open Filter MeasureTheory Set
noncomputable section

abbrev EntropyAllowed (X : Type*) [MeasurableSpace X] := {s : Set X // MeasurableSet s}

structure FiniteEntropyBank {X : Type*} [MeasurableSpace X] (I : Set (EntropyAllowed X)) where
  size : ℕ
  sets : Fin size → EntropyAllowed X
  allowed : ∀ j, sets j ∈ I
  weight : Fin size → ℝ
  weight_nonneg : ∀ j, 0≤weight j
  weight_sum : ∑ j, weight j = 1

namespace FiniteEntropyBank
variable {X : Type*} [MeasurableSpace X] {I : Set (EntropyAllowed X)}

def cover (B : FiniteEntropyBank I) (x : X) : ℝ :=
  ∑ j, (B.sets j).val.indicator (fun _=>B.weight j) x

theorem cover_measurable (B : FiniteEntropyBank I) : Measurable B.cover := by
  unfold cover
  exact Finset.measurable_sum _ (fun j _ => measurable_const.indicator (B.sets j).property)

theorem cover_bounds (B : FiniteEntropyBank I) (x : X) : 0≤B.cover x ∧ B.cover x≤1 := by
  unfold cover
  constructor
  · apply Finset.sum_nonneg
    intro j _
    by_cases h : x∈(B.sets j).val
    · simpa only [indicator_of_mem h] using B.weight_nonneg j
    · simp only [indicator_of_notMem h,le_refl]
  · rw [← B.weight_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : x∈(B.sets j).val
    · simp only [indicator_of_mem h,le_refl]
    · simpa only [indicator_of_notMem h] using B.weight_nonneg j

variable (π : Measure X) [IsProbabilityMeasure π]

def value (B : FiniteEntropyBank I) : EntropyL1 π :=
  ∑ j, B.weight j • entropyIndicator π (B.sets j)

theorem value_mem (B : FiniteEntropyBank I) : B.value π∈entropyFiniteHull π I := by
  unfold value entropyFiniteHull
  exact mem_convexHull_of_exists_fintype B.weight (fun j=>entropyIndicator π (B.sets j))
    B.weight_nonneg B.weight_sum (fun j=>mem_image_of_mem _ (B.allowed j)) rfl

theorem value_read (B : FiniteEntropyBank I) : (B.value π : X→ℝ) =ᵐ[π] B.cover := by
  have hRead (j : Fin B.size) : ((B.weight j • entropyIndicator π (B.sets j) : EntropyL1 π) : X→ℝ)
      =ᵐ[π] (B.sets j).val.indicator (fun _=>B.weight j) := by
    filter_upwards [Lp.coeFn_smul (B.weight j) (entropyIndicator π (B.sets j)),entropyIndicator_read π (B.sets j)]
      with x he hj
    rw [he,Pi.smul_apply,smul_eq_mul,hj]
    by_cases h : x∈(B.sets j).val
    · simp only [indicator_of_mem h,mul_one]
    · simp only [indicator_of_notMem h,mul_zero]
  have h (s : Finset (Fin B.size)) : ((∑ j∈s, B.weight j • entropyIndicator π (B.sets j) : EntropyL1 π) : X→ℝ)
      =ᵐ[π] (fun x=>∑ j∈s, (B.sets j).val.indicator (fun _=>B.weight j) x) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,Pi.zero_def] using (Lp.coeFn_zero ℝ 1 π)
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (B.weight j • entropyIndicator π (B.sets j))
        (∑ l∈s, B.weight l • entropyIndicator π (B.sets l)),hRead j,ih] with x h1 h2 h3
      rw [h1,Pi.add_apply,h2,h3]
  exact h Finset.univ

theorem value_range_iff (a : EntropyL1 π) :
    a∈entropyFiniteHull π I ↔ ∃ B : FiniteEntropyBank I, B.value π=a := by
  constructor
  · intro ha
    obtain ⟨K,hK,w,z,hw,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp ha
    choose J hJ hE using hz
    let e := Fintype.equivFin K
    have hsum : ∑ j, w (e.symm j)=1 :=
      (e.symm.sum_comp w).trans hs
    refine ⟨⟨Fintype.card K,J∘e.symm,fun j=>hJ _,w∘e.symm,fun j=>hw _,hsum⟩,?_⟩
    unfold value
    calc
      _ = ∑ j : Fin (Fintype.card K), w (e.symm j) • z (e.symm j) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [Function.comp_apply]
        rw [hE]
      _ = ∑ j, w j • z j := e.symm.sum_comp (fun j=>w j • z j)
      _ = a := he
  · rintro ⟨B,rfl⟩
    exact B.value_mem π
end FiniteEntropyBank

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.FiniteEntropyBank.value_range_iff
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.FiniteEntropyBank.value_read
