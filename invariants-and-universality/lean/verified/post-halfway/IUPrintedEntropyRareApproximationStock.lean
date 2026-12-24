module
public import IUPrintedEntropyCountableFlattenStock
public import IUPrintedEntropyFiniteOptimalCertificateStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
variable {I : Set (EntropyAllowed X)}

def entropyGeometricWeight (n : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ (n+1)

theorem entropyGeometricWeight_pos (n : ℕ) : 0<entropyGeometricWeight n := by
  unfold entropyGeometricWeight
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_pos.mpr (Ne.symm ENNReal.top_ne_ofNat)).ne')

theorem entropyGeometricWeight_sum : ∑' n, entropyGeometricWeight n=1 := by
  simp only [entropyGeometricWeight,ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv]
  exact ENNReal.inv_mul_cancel (Ne.symm (NeZero.ne' 2)) (Ne.symm ENNReal.top_ne_ofNat)

theorem entropyFiniteApprox_aeAndRare {a : EntropyL1 π} (ha : a∈entropyClosedHull π I)
    (hf : entropyLogIntegral π a≠∞) :
    ∃ F : ℕ→FiniteEntropyBank I,
      (∀ᵐ x ∂π, Tendsto (fun n=>(F n).cover x) atTop (𝓝 (positiveEntropyRepresentative π a x))) ∧
      ∀ n, π {x | (F n).cover x < positiveEntropyRepresentative π a x/2} ≤ entropyGeometricWeight n := by
  let A := positiveEntropyRepresentative π a
  have hAm := positiveEntropyRepresentative_measurable π a
  have hAp (x : X) : 0<A x := (positiveEntropyRepresentative_bounds π a x).1
  obtain ⟨L,hL,hT⟩ := mem_closure_iff_seq_limit.mp ha
  choose P hP using fun n=>(FiniteEntropyBank.value_range_iff (I:=I) π (L n)).mp (hL n)
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  let G n := P (φ n)
  have hGAE : ∀ᵐ x ∂π, ∀ n, L (φ n) x=(G n).cover x := ae_all_iff.mpr (fun n => by
    rw [← hP (φ n)]
    exact (G n).value_read π)
  have hlim : ∀ᵐ x ∂π, Tendsto (fun n=>(G n).cover x) atTop (𝓝 (A x)) := by
    filter_upwards [hφ,hGAE,positiveEntropyRepresentative_ae π (entropyClosedHull_subset_unit π I ha) hf]
      with x hx hg he
    change Tendsto (fun n=>(G n).cover x) atTop (𝓝 (positiveEntropyRepresentative π a x))
    rw [he]
    exact hx.congr (fun n=>hg n)
  let bad (n : ℕ) : Set X := {x | (G n).cover x < A x/2}
  have hbad (n : ℕ) : MeasurableSet (bad n) := measurableSet_lt (G n).cover_measurable (hAm.div_const 2)
  let ind (n : ℕ) := (bad n).indicator (fun _=>(1:ℝ≥0∞))
  have hInd : ∀ᵐ x ∂π, Tendsto (fun n=>ind n x) atTop (𝓝 (0:ℝ≥0∞)) := by
    filter_upwards [hlim] with x hx
    have he : ∀ᶠ n in atTop, (G n).cover x>A x/2 :=
      hx.eventually (lt_mem_nhds (by linarith [hAp x] : A x/2<A x))
    exact (tendsto_const_nhds (x:=(0:ℝ≥0∞))).congr' (he.mono fun n hn => by
      have h : x∉bad n := not_lt_of_ge hn.le
      exact (indicator_of_notMem h _).symm)
  have hbadT : Tendsto (fun n => π (bad n)) atTop (𝓝 (0:ℝ≥0∞)) := by
    have hi (n : ℕ) : ∫⁻ x, ind n x ∂π=π (bad n) := lintegral_indicator_one (hbad n)
    have ht := tendsto_lintegral_of_dominated_convergence (μ:=π) (fun _=>(1:ℝ≥0∞))
      (fun n=>measurable_const.indicator (hbad n)) (fun n=>Eventually.of_forall (fun x=>by by_cases h : x∈bad n <;> simp [h]))
      (by simp) hInd
    change Tendsto (fun n=>∫⁻ y, ind n y ∂π) atTop (𝓝 (∫⁻ y, (0:ℝ≥0∞) ∂π)) at ht
    simpa only [hi,lintegral_zero] using ht
  have select (n : ℕ) : ∃ k≥n, π (bad k)≤entropyGeometricWeight n := by
    have ht : ∀ᶠ k in atTop, π (bad k)<entropyGeometricWeight n :=
      hbadT.eventually (gt_mem_nhds (entropyGeometricWeight_pos n))
    obtain ⟨k,hk,hb⟩ := (eventually_ge_atTop n |>.and ht).exists
    exact ⟨k,hk,hb.le⟩
  choose k hk hkm using select
  have hK : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  exact ⟨fun n=>G (k n),hlim.mono (fun _ hx=>hx.comp hK),hkm⟩

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.entropyFiniteApprox_aeAndRare
