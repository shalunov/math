module
public import IUPrintedEntropyCertificateValueStock
public import Mathlib.MeasureTheory.Function.LpOrder

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
variable {I : Set {s : Set X // MeasurableSet s}}

omit [IsProbabilityMeasure π] in
def positiveEntropyRepresentative (a : EntropyL1 π) (x : X) : ℝ :=
  if 0<entropyUnitRepresentative π a x then entropyUnitRepresentative π a x else 1

omit [IsProbabilityMeasure π] in
theorem positiveEntropyRepresentative_measurable (a : EntropyL1 π) :
    Measurable (positiveEntropyRepresentative π a) := by
  unfold positiveEntropyRepresentative
  exact (entropyUnitRepresentative_measurable π a).ite
    (measurableSet_lt measurable_const (entropyUnitRepresentative_measurable π a)) measurable_const

omit [IsProbabilityMeasure π] in
theorem positiveEntropyRepresentative_bounds (a : EntropyL1 π) (x : X) :
    0<positiveEntropyRepresentative π a x ∧ positiveEntropyRepresentative π a x≤1 := by
  unfold positiveEntropyRepresentative
  split_ifs with h
  · exact ⟨h,(entropyUnitRepresentative_bounds π a x).2⟩
  · exact ⟨zero_lt_one,le_rfl⟩

theorem positiveEntropyRepresentative_ae {a : EntropyL1 π} (ha : a∈entropyUnitInterval π)
    (hf : entropyLogIntegral π a ≠ ∞) :
    positiveEntropyRepresentative π a =ᵐ[π] (a : X→ℝ) := by
  filter_upwards [entropyUnitRepresentative_ae π a ha,entropyLogIntegral_pos_ae π hf] with x h hp
  simp only [positiveEntropyRepresentative,h,ite_eq_left hp]

theorem finiteMin_actual_reciprocal_certificate (hI : I.Nonempty) (hfin : entropyValue π I ≠ ∞) :
    ∃ a∈entropyClosedHull π I, entropyLogIntegral π a = entropyValue π I ∧
      IsReciprocalCertificate π I (positiveEntropyRepresentative π a) ∧
      functionEntropy π (positiveEntropyRepresentative π a) = entropyValue π I := by
  obtain ⟨a,ha,hV,⟨xs,hxs,hconv⟩,_⟩ := entropyValue_finite_limitWitness π hI hfin
  have hfin' : entropyLogIntegral π a ≠ ∞ := hV.trans_ne hfin
  let b := positiveEntropyRepresentative π a
  have hbAe : b =ᵐ[π] (a : X→ℝ) :=
    positiveEntropyRepresentative_ae π (entropyClosedHull_subset_unit π I ha) hfin'
  have hb : ∀ x, 0<b x ∧ b x≤1 := positiveEntropyRepresentative_bounds π a
  have hbM : Measurable b := positiveEntropyRepresentative_measurable π a
  obtain ⟨φ,hφ,hP⟩ := (tendstoInMeasure_of_tendsto_Lp hconv).exists_seq_tendsto_ae
  let bs (n : ℕ) := clippedReciprocalCandidate π (entropyEps (φ n)) (xs (φ n))
  have hbsCert (n : ℕ) : IsReciprocalCertificate π I (bs n) :=
    regularizedMin_clipped_certificate π (entropyEps_pos _) (hxs _).1
      (fun c hc=>(hxs _).2.trans_le (entropyRegMin_lower π hc _))
  have hrep : ∀ᵐ x ∂π, ∀ n, entropyUnitRepresentative π (xs (φ n)) x = xs (φ n) x :=
    ae_all_iff.mpr (fun n => entropyUnitRepresentative_ae π _ (entropyClosedHull_subset_unit π I (hxs (φ n)).1))
  have hbs : ∀ᵐ x ∂π, Tendsto (fun n=>bs n x) atTop (𝓝 (b x)) := by
    filter_upwards [hP,hrep,hbAe,entropyLogIntegral_pos_ae π hfin',(entropyUnitInterval_iff π a).mp
      (entropyClosedHull_subset_unit π I ha)] with x hx hr he _ hu
    have hε := entropyEps_tendsto_zero.comp hφ.tendsto_atTop
    have ht : Tendsto (fun n=> min 1 (xs (φ n) x+entropyEps (φ n))) atTop (𝓝 (a x)) := by
      simpa only [add_zero,min_eq_right hu.2,Function.comp_apply] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).min (hx.add hε))
    rw [he]
    exact ht.congr (fun n=>by simp only [bs,clippedReciprocalCandidate,hr n])
  have hLim : ∀ᵐ x ∂π, Tendsto (fun n=>ENNReal.ofReal ((bs n x)⁻¹)) atTop
      (𝓝 (ENNReal.ofReal ((b x)⁻¹))) :=
    hbs.mono fun x hx=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.inv₀ (hb x).1.ne')
  refine ⟨a,ha,hV,⟨hbM,hb,?_⟩,?_⟩
  · intro J hJ
    let f (n : ℕ) (x : X) := ENNReal.ofReal ((bs n x)⁻¹)
    calc
      _ = ∫⁻ x in J.val, Filter.liminf (fun n=>f n x) atTop ∂π := by
        apply lintegral_congr_ae
        exact (ae_restrict_of_ae hLim).mono fun x hx=> hx.liminf_eq.symm
      _ ≤ Filter.liminf (fun n=> ∫⁻ x in J.val, f n x ∂π) atTop :=
        lintegral_liminf_le (fun n=>(hbsCert n).1.inv.ennreal_ofReal)
      _ ≤ 1 := by
        rw [Filter.liminf_eq_iSup_iInf_of_nat]
        apply iSup_le
        intro n
        exact (iInf_le_of_le n (iInf_le_of_le (le_refl n) le_rfl)).trans
          ((hbsCert n).2.2 J hJ)
  · unfold functionEntropy
    exact (lintegral_congr_ae (hbAe.mono fun _ he=> congrArg extendedLogLoss he)).trans hV

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.finiteMin_actual_reciprocal_certificate
