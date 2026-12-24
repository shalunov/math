module
public import IUPrintedEntropyWordRateBaseStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal BigOperators Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
variable {I : Set (EntropyAllowed X)} {η : ℝ}

def entropyCertificateTrunc (b : X→ℝ) (k : ℕ) (x : X) : ℝ :=
  max (b x) (Real.exp (-(k:ℝ)))

omit [IsProbabilityMeasure π] in
theorem entropyCertificateTrunc_valid {b : X→ℝ} (hb : IsReciprocalCertificate π I b) (k : ℕ) :
    IsReciprocalCertificate π I (entropyCertificateTrunc b k) := by
  refine ⟨hb.1.max measurable_const,fun x=>⟨(hb.2.1 x).1.trans_le (le_max_left _ _),
    max_le (hb.2.1 x).2 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg k)))⟩,?_⟩
  intro J hJ
  refine (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal ?_).trans (hb.2.2 J hJ)
  rw [←one_div,←one_div]
  exact div_le_div_of_nonneg_left zero_le_one (hb.2.1 x).1 (le_max_left _ _)

theorem entropyCertificateTrunc_integrable {b : X→ℝ} (hb : IsReciprocalCertificate π I b) (k : ℕ) :
    Integrable (fun x=> -Real.log (entropyCertificateTrunc b k x)) π := by
  have h := entropyCertificateTrunc_valid π hb k
  apply Integrable.of_bound (Real.measurable_log.comp h.1).neg.aestronglyMeasurable (k:ℝ)
  exact Eventually.of_forall (fun x=>by
    change ‖-Real.log (entropyCertificateTrunc b k x)‖ ≤ (k:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos (h.2.1 x).1.le (h.2.1 x).2))]
    have hL := neg_le_neg (Real.log_le_log (Real.exp_pos (-(k:ℝ))) (le_max_right (b x) _))
    simpa only [Real.log_exp,neg_neg,entropyCertificateTrunc] using hL)

omit [IsProbabilityMeasure π] in
theorem entropyCertificateTrunc_tendsto {b : X→ℝ} (hb : IsReciprocalCertificate π I b) :
    Tendsto (fun k=>functionEntropy π (entropyCertificateTrunc b k)) atTop (𝓝 (functionEntropy π b)) := by
  unfold functionEntropy
  apply lintegral_tendsto_of_tendsto_of_monotone
  · exact fun k => extendedLogLoss_measurable.comp_aemeasurable (entropyCertificateTrunc_valid π hb k).1.aemeasurable
  · exact Eventually.of_forall (fun x i j hij => by
      have hp₁ := ((entropyCertificateTrunc_valid π hb i).2.1 x).1
      have hp₂ := ((entropyCertificateTrunc_valid π hb j).2.1 x).1
      simp only [extendedLogLoss,ite_eq_left hp₁,ite_eq_left hp₂]
      exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hp₂
        (max_le_max le_rfl (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hij)))))))
  · exact Eventually.of_forall (fun x=>by
      have ht : Tendsto (fun n : ℕ=>Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      have h : ∀ᶠ n : ℕ in atTop, Real.exp (-(n:ℝ)) < b x :=
        ht.eventually (gt_mem_nhds (hb.2.1 x).1)
      exact (tendsto_const_nhds (x:=extendedLogLoss (b x))).congr' (h.mono fun n hn=>by
        simp only [entropyCertificateTrunc,max_eq_left hn.le]))

theorem certificateSup_le_rate_liminf (hη : η<1) :
    certificateSup π I≤liminf (wordCoverRate π I η) atTop := by
  apply iSup_le
  intro b
  exact le_of_tendsto' (entropyCertificateTrunc_tendsto π b.property) (fun k=>
    bounded_certificate_le_rate_liminf π I η hη (entropyCertificateTrunc_valid π b.property k)
      (entropyCertificateTrunc_integrable π b.property k))

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.certificateSup_le_rate_liminf
