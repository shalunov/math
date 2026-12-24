module
public import IUPrintedEntropyFiniteBankStock
public import IUPrintedEntropyRandomBankStock
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

structure CountableEntropyBank {X : Type*} [MeasurableSpace X] (I : Set (EntropyAllowed X)) where
  sets : ℕ → EntropyAllowed X
  allowed : ∀ i, sets i∈I
  weight : ℕ → ℝ≥0∞
  weight_sum : ∑' i, weight i=1

namespace CountableEntropyBank
variable {X : Type*} [MeasurableSpace X] {I : Set (EntropyAllowed X)}

def coverENN (B : CountableEntropyBank I) : X→ℝ≥0∞ :=
  countableMixtureCoverage B.weight (fun i=>(B.sets i).val)

def cover (B : CountableEntropyBank I) (x : X) : ℝ := (B.coverENN x).toReal

theorem weight_le (B : CountableEntropyBank I) (i : ℕ) : B.weight i≤1 :=
  (ENNReal.le_tsum i).trans_eq B.weight_sum

theorem coverENN_le (B : CountableEntropyBank I) (x : X) : B.coverENN x≤1 := by
  unfold coverENN countableMixtureCoverage
  rw [←B.weight_sum]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases h : x∈(B.sets i).val <;> simp [h]

theorem cover_bounds (B : CountableEntropyBank I) (x : X) : 0≤B.cover x ∧ B.cover x≤1 :=
  ⟨ENNReal.toReal_nonneg, by
    simpa only [cover,ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (B.coverENN_le x)⟩

theorem cover_measurable (B : CountableEntropyBank I) : Measurable B.cover :=
  (countableMixtureCoverage_measurable B.weight _ (fun i=>(B.sets i).property)).ennreal_toReal

private theorem sumPrefix_le (B : CountableEntropyBank I) (n : ℕ) :
    ∑ i∈Finset.range n, (B.weight i).toReal≤1 := by
  have hs := (ENNReal.sum_le_tsum (f:=B.weight) (Finset.range n)).trans_eq B.weight_sum
  have h := ENNReal.toReal_mono ENNReal.one_ne_top hs
  rw [ENNReal.toReal_sum (fun i _ => (lt_of_le_of_lt (B.weight_le i) ENNReal.one_lt_top).ne),
    ENNReal.toReal_one] at h
  exact h

def truncation (B : CountableEntropyBank I) (n : ℕ) : FiniteEntropyBank I where
  size := n+1
  sets := Fin.lastCases (B.sets 0) (fun i=>B.sets i)
  allowed := by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.lastCases_last] using B.allowed 0
    · simpa only [Fin.lastCases_castSucc] using B.allowed j
  weight := Fin.lastCases (1-∑ i∈Finset.range n, (B.weight i).toReal)
    (fun i=>(B.weight i).toReal)
  weight_nonneg := by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.lastCases_last] using sub_nonneg.mpr (sumPrefix_le B n)
    · simpa only [Fin.lastCases_castSucc] using (ENNReal.toReal_nonneg (a:=B.weight j))
  weight_sum := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
    rw [Fin.sum_univ_eq_sum_range (fun i=>(B.weight i).toReal) n]
    ring

theorem prefix_cover_tendsto (B : CountableEntropyBank I) (x : X) :
    Tendsto (fun n => (B.truncation n).cover x) atTop (𝓝 (B.cover x)) := by
  let f (i : ℕ) := (B.sets i).val.indicator (fun _=> B.weight i) x
  have hsum : ∑' i, f i = B.coverENN x := rfl
  have hf : ∑' i, f i ≠ ∞ := hsum.trans_ne ((B.coverENN_le x).trans_lt ENNReal.one_lt_top).ne
  have hx : Tendsto (fun n=> ∑ i∈Finset.range n, (f i).toReal) atTop (𝓝 (B.cover x)) := by
    have h := (ENNReal.hasSum_toReal hf).tendsto_sum_nat
    rwa [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf),hsum] at h
  have hw : Tendsto (fun n=> ∑ i∈Finset.range n, (B.weight i).toReal) atTop (𝓝 (1:ℝ)) := by
    have h := (ENNReal.hasSum_toReal (B.weight_sum.trans_ne ENNReal.one_ne_top)).tendsto_sum_nat
    rwa [← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (B.weight_sum.trans_ne ENNReal.one_ne_top)),
      B.weight_sum,ENNReal.toReal_one] at h
  have hz : Tendsto (fun n => (1-∑ i∈Finset.range n, (B.weight i).toReal) *
      (B.sets 0).val.indicator (fun _=>(1:ℝ)) x) atTop (𝓝 0) := by
    simpa only [sub_self,zero_mul] using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hw).mul
      (tendsto_const_nhds (x:=(B.sets 0).val.indicator (fun _=>(1:ℝ)) x))
  have ht := hx.add hz
  rw [add_zero] at ht
  apply ht.congr
  intro n
  unfold FiniteEntropyBank.cover truncation
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
  rw [Fin.sum_univ_eq_sum_range (fun i=>(B.sets i).val.indicator (fun _=>(B.weight i).toReal) x) n]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : x∈(B.sets i).val <;> simp [f,h]
  · by_cases h : x∈(B.sets 0).val <;> simp [h]

variable (π : Measure X) [IsProbabilityMeasure π]

theorem coverMemLp (B : CountableEntropyBank I) : MemLp B.cover 1 π :=
  MemLp.of_bound B.cover_measurable.aestronglyMeasurable 1
    (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (B.cover_bounds x).1]; exact (B.cover_bounds x).2))

def value (B : CountableEntropyBank I) : EntropyL1 π := (B.coverMemLp π).toLp B.cover

theorem value_read (B : CountableEntropyBank I) : (B.value π : X→ℝ) =ᵐ[π] B.cover :=
  (B.coverMemLp π).coeFn_toLp

theorem value_in_closedHull (B : CountableEntropyBank I) : B.value π∈entropyClosedHull π I := by
  have h₁ (n : ℕ) : dist ((B.truncation n).value π) (B.value π) =
      ∫ x, |(B.truncation n).cover x-B.cover x| ∂π := by
    rw [entropyL1_dist_eq]
    apply integral_congr_ae
    filter_upwards [(B.truncation n).value_read π,B.value_read π] with x h1 h2
    rw [h1,h2]
  have h₂ : Tendsto (fun n => ∫x, |(B.truncation n).cover x-B.cover x| ∂π) atTop (𝓝 (0:ℝ)) := by
    rw [←integral_zero X ℝ]
    apply tendsto_integral_of_dominated_convergence (fun _=>(1:ℝ))
    · exact fun n=>(continuous_abs.measurable.comp ((B.truncation n).cover_measurable.sub B.cover_measurable)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall (fun x=>by
        have h1 := (B.truncation n).cover_bounds x
        have h2 := B.cover_bounds x
        rw [Real.norm_eq_abs,abs_abs]
        exact abs_le.mpr ⟨by linarith,by linarith⟩)
    · exact Eventually.of_forall (fun x=>by
        change Tendsto (fun n=> |(B.truncation n).cover x-B.cover x|) atTop (𝓝 (0:ℝ))
        simpa only [sub_self,abs_zero] using ((B.prefix_cover_tendsto x).sub (tendsto_const_nhds :
          Tendsto (fun _ : ℕ=>B.cover x) atTop (𝓝 (B.cover x)))).abs)
  have hc : Tendsto (fun n=>(B.truncation n).value π) atTop (𝓝 (B.value π)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [h₁] using h₂
  exact (entropyClosedHull_closed π I).mem_of_tendsto hc (Eventually.of_forall
    (fun n=>subset_closure ((B.truncation n).value_mem π)))
end CountableEntropyBank

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.CountableEntropyBank.value_in_closedHull
