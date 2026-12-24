module
public import IUPrintedEntropyExtendedLogLimitStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open Filter MeasureTheory Set
noncomputable section

section MonotoneMinima
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniform midpoint gaps allow the increasing minimum interchange with
the actual strong topology, even if the closed hull is not norm compact. -/
theorem unique_common_minBound_of_increasing_midpointGap
    {C : Set E} (hC : IsClosed C) (hConv : Convex ℝ C)
    (F : ℕ→E→ℝ) (hCont : ∀ n, ContinuousOn (F n) C)
    (hInc : ∀ a∈C, Monotone (fun n=>F n a))
    (x : ℕ→E) (hx : ∀ n, x n∈C) (hMin : ∀ n a, a∈C → F n (x n)≤F n a)
    (hBdd : BddAbove (range fun n=>F n (x n))) {K : ℝ} (hK : 0<K)
    (hGap : ∀ n a, a∈C → ∀ b, b∈C →
      K*(dist a b)^2 ≤ F n a+F n b-2*F n ((1/2:ℝ) • a+(1/2:ℝ) • b)) :
    ∃ a, a∈C ∧ (∀ n, F n a ≤ sSup (range fun n=>F n (x n))) ∧ Tendsto x atTop (𝓝 a) ∧
      ∀ b, b∈C ∧ (∀ n, F n b ≤ sSup (range fun n=>F n (x n))) → b=a := by
  let M := sSup (range fun n=>F n (x n))
  have hle (n : ℕ) : F n (x n) ≤ M := le_csSup hBdd (mem_range_self n)
  have hNear (t : ℝ) (ht : t<M) : ∃ N, t < F N (x N) := by
    obtain ⟨v,⟨N,rfl⟩,hv⟩ := exists_lt_of_lt_csSup (range_nonempty _) ht
    exact ⟨N,hv⟩
  have hCau : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    have hpos : 0 < K*δ^2/3 := by positivity
    obtain ⟨N,hN⟩ := hNear (M-K*δ^2/3) (sub_lt_self _ hpos)
    refine ⟨N,?_⟩
    intro i hi j hj
    have hmid := hConv (hx i) (hx j) (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ))
      (by norm_num : (1/2:ℝ)+1/2=1)
    have hi' := ((hInc _ (hx i)) hi).trans (hle i)
    have hj' := ((hInc _ (hx j)) hj).trans (hle j)
    have hmid' := hMin N _ hmid
    have hg := hGap N _ (hx i) _ (hx j)
    by_contra! h
    have hSq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h 2) hK.le
    change F N (x i) ≤ M at hi'
    change F N (x j) ≤ M at hj'
    nlinarith [hpos]
  obtain ⟨a,hTa⟩ := cauchySeq_tendsto_of_complete hCau
  have ha : a∈C := hC.mem_of_tendsto hTa (Eventually.of_forall hx)
  have hTC : Tendsto x atTop (𝓝[C] a) :=
    tendsto_inf.mpr ⟨hTa,tendsto_principal.mpr (Eventually.of_forall hx)⟩
  have hFa (n : ℕ) : F n a ≤ M := by
    apply le_of_tendsto ((hCont n a ha).tendsto.comp hTC)
    exact (eventually_ge_atTop n).mono fun i hi => ((hInc _ (hx i)) hi).trans (hle i)
  refine ⟨a,ha,hFa,hTa,?_⟩
  intro b hb
  by_contra hba
  have hD : 0<dist a b := dist_pos.mpr (fun e=>hba e.symm)
  have hpos : 0 < K*(dist a b)^2/3 := by positivity
  obtain ⟨N,hN⟩ := hNear (M-K*(dist a b)^2/3) (sub_lt_self _ hpos)
  have hmid := hConv ha hb.1 (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ))
    (by norm_num : (1/2:ℝ)+1/2=1)
  have hm := hMin N _ hmid
  have hg := hGap N _ ha _ hb.1
  have hBN : F N b ≤ M := hb.2 N
  nlinarith [hFa N,hBN,hpos]

end MonotoneMinima

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

def entropyRegMin (I : Set {s : Set X // MeasurableSet s}) (n : ℕ) : ℝ :=
  sInf (regularizedLogIntegral π (entropyEps n) '' entropyClosedHull π I)

def entropyValue (I : Set {s : Set X // MeasurableSet s}) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (entropyRegMin π I n)

theorem entropyRegMin_realized {I : Set {s : Set X // MeasurableSet s}} (hI : I.Nonempty) (n : ℕ) :
    ∃ a ∈ entropyClosedHull π I, regularizedLogIntegral π (entropyEps n) a = entropyRegMin π I n :=
  regularizedLogIntegral_min_on_hull π (entropyEps_pos _) (entropyEps_le_one _) hI

theorem entropyRegMin_nonneg {I : Set {s : Set X // MeasurableSet s}} (hI : I.Nonempty) (n : ℕ) :
    0≤entropyRegMin π I n := by
  obtain ⟨a,ha,h⟩ := entropyRegMin_realized π hI n
  rw [←h]
  exact regularizedLogIntegral_nonneg_in_hull π (entropyEps_pos n) ha

theorem entropyRegMin_lower {I : Set {s : Set X // MeasurableSet s}}
    {a : EntropyL1 π} (ha : a ∈ entropyClosedHull π I) (n : ℕ) :
    entropyRegMin π I n≤regularizedLogIntegral π (entropyEps n) a := by
  unfold entropyRegMin
  refine csInf_le ?_ (mem_image_of_mem _ ha)
  refine ⟨0,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact regularizedLogIntegral_nonneg_in_hull π (entropyEps_pos n) hb

theorem entropyValue_lower {I : Set {s : Set X // MeasurableSet s}}
    {a : EntropyL1 π} (ha : a ∈ entropyClosedHull π I) :
    entropyValue π I ≤ entropyLogIntegral π a := by
  rw [entropyLogIntegral_eq_iSup π (entropyClosedHull_subset_unit π I ha)]
  apply iSup_le
  intro n
  exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (entropyRegMin_lower π ha n))

theorem entropyValue_finite_limitWitness {I : Set {s : Set X // MeasurableSet s}} (hI : I.Nonempty)
    (hfin : entropyValue π I ≠ ∞) :
    ∃ a, a∈entropyClosedHull π I ∧ entropyLogIntegral π a = entropyValue π I ∧
      (∃ x : ℕ → EntropyL1 π, (∀ n, x n ∈ entropyClosedHull π I ∧
        regularizedLogIntegral π (entropyEps n) (x n) = entropyRegMin π I n) ∧
        Tendsto x atTop (𝓝 a)) ∧
      ∀ b, b∈entropyClosedHull π I ∧ entropyLogIntegral π b = entropyValue π I → b=a := by
  let C := entropyClosedHull π I
  let F (n : ℕ) := regularizedLogIntegral π (entropyEps n)
  choose x hx hRealizes using entropyRegMin_realized π hI
  have hV (n : ℕ) : F n (x n) ≤ (entropyValue π I).toReal := by
    have h := ENNReal.toReal_mono hfin (le_iSup (fun m => ENNReal.ofReal (entropyRegMin π I m)) n)
    rw [ENNReal.toReal_ofReal (entropyRegMin_nonneg π hI n)] at h
    exact (hRealizes n).trans_le h
  have hB' : ∀ z∈range (fun n=>F n (x n)), z ≤ (entropyValue π I).toReal := by
    rintro _ ⟨n,rfl⟩
    exact hV n
  have hB : BddAbove (range fun n=>F n (x n)) := ⟨_,hB'⟩
  let M := sSup (range fun n=>F n (x n))
  have hM₀ : ENNReal.ofReal M = entropyValue π I := by
    apply le_antisymm
    · refine (ENNReal.ofReal_le_ofReal (csSup_le (range_nonempty _) hB')).trans_eq
        (ENNReal.ofReal_toReal hfin)
    · apply iSup_le
      intro n
      exact ENNReal.ofReal_le_ofReal ((hRealizes n).symm.trans_le (le_csSup hB (mem_range_self n)))
  have hCont (n : ℕ) : ContinuousOn (F n) C :=
    (regularizedLogIntegral_continuousOn_unit π (entropyEps_pos n)).mono (entropyClosedHull_subset_unit π I)
  have hInc (a : EntropyL1 π) (ha : a∈C) : Monotone (fun n=>F n a) := by
    intro i j hij
    exact integral_mono_ae (regularizedLogLoss_integrable π (entropyEps_pos i) (entropyClosedHull_subset_unit π I ha))
      (regularizedLogLoss_integrable π (entropyEps_pos j) (entropyClosedHull_subset_unit π I ha))
      (((entropyUnitInterval_iff π a).mp (entropyClosedHull_subset_unit π I ha)).mono fun _ h =>
        regularizedLogLoss_antitone_eps (entropyEps_pos j) (entropyEps_antitone hij) h.1 h.2)
  have hMin (n : ℕ) (a : EntropyL1 π) (ha : a∈C) : F n (x n)≤F n a :=
    (hRealizes n).trans_le (entropyRegMin_lower π ha n)
  have hGap (n : ℕ) (a : EntropyL1 π) (ha : a∈C) (b : EntropyL1 π) (hb : b∈C) :
      (1/16:ℝ)*(dist a b)^2 ≤ F n a+F n b-2*F n ((1/2:ℝ) • a+(1/2:ℝ) • b) := by
    simpa only [F,entropyMidpoint,div_eq_mul_inv,mul_comm,one_mul] using
      regularizedLogIntegral_midpointGap π (entropyEps_pos n) (entropyEps_le_one n)
        (entropyClosedHull_subset_unit π I ha) (entropyClosedHull_subset_unit π I hb)
  obtain ⟨a,ha,hFa,hTa,hu⟩ := unique_common_minBound_of_increasing_midpointGap
    (entropyClosedHull_closed π I) (entropyClosedHull_convex π I) F hCont hInc x hx hMin hB
    (by norm_num : 0<(1/16:ℝ)) hGap
  refine ⟨a,ha,le_antisymm ?_ (entropyValue_lower π ha),⟨x,fun n=>⟨hx n,hRealizes n⟩,hTa⟩,?_⟩
  · rw [entropyLogIntegral_eq_iSup π (entropyClosedHull_subset_unit π I ha),← hM₀]
    exact iSup_le fun n => ENNReal.ofReal_le_ofReal (hFa n)
  · intro b hb
    refine hu b ⟨hb.1,fun n => ?_⟩
    have h : ENNReal.ofReal (F n b) ≤ ENNReal.ofReal M := by
      rw [hM₀,← hb.2,entropyLogIntegral_eq_iSup π (entropyClosedHull_subset_unit π I hb.1)]
      exact le_iSup (fun j=>ENNReal.ofReal (F j b)) n
    have h0 : 0≤M := (entropyRegMin_nonneg π hI 0).trans
      ((hRealizes 0).symm.trans_le (le_csSup hB (mem_range_self 0)))
    exact (ENNReal.ofReal_le_ofReal_iff h0).mp h

theorem entropyValue_finite_attained_unique {I : Set {s : Set X // MeasurableSet s}} (hI : I.Nonempty)
    (hfin : entropyValue π I ≠ ∞) :
    ∃! a, a∈entropyClosedHull π I ∧ entropyLogIntegral π a = entropyValue π I := by
  obtain ⟨a,ha,hV,_,hu⟩ := entropyValue_finite_limitWitness π hI hfin
  exact ⟨a,⟨ha,hV⟩,hu⟩

theorem entropyValue_min_attained {I : Set {s : Set X // MeasurableSet s}} (hI : I.Nonempty) :
    ∃ a∈entropyClosedHull π I, entropyLogIntegral π a = entropyValue π I := by
  by_cases hfin : entropyValue π I = ∞
  · obtain ⟨a,ha⟩ := entropyClosedHull_nonempty π hI
    refine ⟨a,ha,?_⟩
    rw [hfin]
    exact top_unique (by simpa only [hfin] using entropyValue_lower π ha)
  · obtain ⟨a,⟨ha,hEq⟩,_⟩ := entropyValue_finite_attained_unique π hI hfin
    exact ⟨a,ha,hEq⟩

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.entropyValue_min_attained
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.entropyValue_finite_attained_unique
