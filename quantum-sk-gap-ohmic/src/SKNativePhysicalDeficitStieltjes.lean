module
public import SKColdPicardMarkedCanonical
public import SKColdOriginalHighFieldCap
public import SKFockGibbsMixtureCutoffClient

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal NNReal
namespace SKCold

/-- Actual continuum self-consistent proper response, assembled from the
literal finite Gibbs *ground mixture* path, with no simplicity
hypothesis, fitted axis matching, or additional comparison gate.
The normalized equal-clock finite marked Gibbs trace remains explicit. -/
theorem physical_fixedPoint_proper_stieltjes_of_marked_fock
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath)
    (s : PhysicalPicardSpectrum Γ K.val) (hI : Integrable K.val)
    (hStrict : (∫ x,K.val x)<Γ)
    (hFix : ∀ t,(physicalFreeLineUpdate μ K).val t=K.val t)
    (hFK : CanonicalPicardMarkedGibbsGate μ Γ) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ,0<w) ∧
      ∀ z : ℝ, 0≤z →
        let S := SKFock.selfBathAxis (s.law : Measure ℝ) z
        (∫ w,w^2/(w^2+z) ∂σ)=S/(1+S^2) := by
  let τ : ProbabilityMeasure ℝ := s.law
  let S := SKFock.selfBathAxis (τ : Measure ℝ)
  let A (n : ℕ) := SKFock.oscillatorLoading (τ : Measure ℝ) n
  let F (z : ℝ) := S z/(1+S z*S z)
  have hp : ∀ᵐ w ∂(τ : Measure ℝ),0<w := s.positive_of_integrable hI
  have hMass : (τ : Measure ℝ).real univ=1 := probReal_univ
  obtain ⟨hχ,hχE⟩ := s.susceptibility hI
  have hχStrict : (∫ w,2/w ∂(τ : Measure ℝ))<Γ := hχE ▸ hStrict
  have hχPos : 0<∫ w,2/w ∂(τ : Measure ℝ) := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hχ).mpr
    · apply (show 0<(τ : Measure ℝ) univ by rw [measure_univ]; exact zero_lt_one).trans_le
      apply measure_mono_ae
      filter_upwards [hp] with w hw
      exact fun _=>ne_of_gt (div_pos (by norm_num) hw)
    · filter_upwards [hp] with w hw
      positivity
  let J (n : ℕ) := SKFock.canonicalCutoffColdBath (τ : Measure ℝ) hp hMass n
  have hL (n : ℕ) (t : ℝ) : (J n).val t≤K.val t :=
    (SKFock.bareTime_le_line (τ : Measure ℝ) n t hp).trans_eq (s.lag t).symm
  have hN (n : ℕ) (t : ℝ) : 0≤(J n).val t := SKFock.bareTime_nonneg (τ : Measure ℝ) n t
  obtain ⟨e,he,hU⟩ := SKFock.bareTime_global_uniform_bound (τ : Measure ℝ) hp hχ
  have hLim (t : ℝ) : Tendsto (fun n=>(J n).val t) atTop (𝓝 (K.val t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,abs_sub_comm,s.lag t]
    exact (hU n t).trans_lt hn
  have hPacket (n : ℕ) : ∃ b : SKFock.CutoffGround (τ : Measure ℝ) Γ n,
      ∀ β>0,∀ t,0<abs t → abs t<β/2 →
        physicalCyclicResponse μ β (SKFock.bareTime (τ : Measure ℝ) n) t=b.gibbsSpinLag β t :=
    hFK τ n ⟨hp,hχ,hχStrict⟩
  choose b htrace using hPacket
  have hEq (n : ℕ) (t : ℝ) : (physicalFreeLineUpdate μ (J n)).val t=(b n).gibbsMixLag t := by
    by_cases h0 : t=0
    · subst t
      let _ : IsProbabilityMeasure (b n).gibbsMixLaw := (b n).gibbsMixLaw_probability
      rw [physicalFreeLineUpdate_at_zero]
      simp only [SKFock.CutoffGround.gibbsMixLag,Passive.line,abs_zero,mul_zero,
        Real.exp_zero,integral_const,probReal_univ,smul_eq_mul,mul_one]
    · obtain ⟨hc,hi,he,hp',hm,hs⟩ :=
        SKFock.canonicalCutoffColdBath_exact (τ : Measure ℝ) hp hMass hχ Γ hχStrict n
      have hA := physicalFixedBath_circle_to_line prior hΓ (J n) hc hi he hp' hm hs t
      apply tendsto_nhds_unique hA
      refine ((b n).gibbsSpinLag_tendsto t).congr' ?_
      filter_upwards [eventually_gt_atTop (2*|t|)] with β hβ
      exact (htrace n β (by linarith [abs_nonneg t]) t (abs_pos.mpr h0) (by linarith)).symm
  let out (n : ℕ) : PhysicalPicardSpectrum Γ (physicalFreeLineUpdate μ (J n)).val :=
    ⟨⟨(b n).gibbsMixLaw,(b n).gibbsMixLaw_probability⟩,(b n).gibbsMixLaw_nonnegative_support,(b n).gibbsMixLaw_ward_exact.le,hEq n⟩
  have hOrig (t : ℝ) : Tendsto (fun n=>(physicalFreeLineUpdate μ (J n)).val t) atTop (𝓝 (K.val t)) := by
    rw [←hFix t]
    exact physicalFreeLineUpdate_tendsto_of_lower_bath prior hΓ K J hN hL hLim t
  obtain ⟨u,φ,hφ,hWeak⟩ := physicalPicardSpectrum_of_pointwise_limit out hOrig
  have hA (z : ℝ) (hz : 0≤z) : Tendsto (fun n=>A (φ n) z) atTop (𝓝 (S z)) :=
    ((SKFock.original_bare_cutoff_axis (τ : Measure ℝ) hp hχ z hz).1).comp hφ.tendsto_atTop
  let R (n : ℕ) := SKFock.selfBathAxis (b n).gibbsMixLaw
  have hu (z : ℝ) (hz : 0≤z) : SKFock.selfBathAxis (u.law : Measure ℝ) z=S z := by
    have huP := u.positive_of_integrable hI
    have hLu : Passive.line (u.law : Measure ℝ)=K.val := (funext u.lag).symm
    have hLs : Passive.line (τ : Measure ℝ)=K.val := (funext s.lag).symm
    have hEq := (Transfer.spectral_integral huP (hLu.symm ▸ hI)).2.2 (Real.sqrt z)
    have hEq' := (Transfer.spectral_integral hp (hLs.symm ▸ hI)).2.2 (Real.sqrt z)
    rw [hLu] at hEq
    rw [hLs] at hEq'
    have h := hEq.symm.trans hEq'
    unfold Passive.axis at h
    rw [Real.sq_sqrt hz] at h
    exact h
  have hR (z : ℝ) (hz : 0<z) : Tendsto (fun n=>R (φ n) z) atTop (𝓝 (S z)) := by
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) (SKFock.bareAxisBCF z hz)
    change Tendsto (fun n=>R (φ n) z) atTop (𝓝 (SKFock.selfBathAxis (u.law : Measure ℝ) z)) at h
    rwa [hu z hz.le] at h
  have hRnn (n : ℕ) : 0≤R n 0 := by
    apply integral_nonneg_of_ae
    filter_upwards [(b n).gibbsMixLaw_nonnegative_support] with w hw
    unfold SKFock.bareKernel
    positivity
  have hS0 : 0<S 0 := by
    dsimp only [S]
    rw [SKFock.selfBathAxis_zero _ hp]
    exact hχPos
  obtain ⟨N,hN'⟩ := eventually_atTop.mp ((hA 0 le_rfl).eventually
    (lt_mem_nhds (show S 0/2<S 0 by linarith)))
  have hRep (n : ℕ) : ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ,0<w) ∧
      ∀ z,0≤z → R n z/(1+R n z*A n z)=∫ w,w^2/(w^2+z) ∂σ := by
    let c := b n
    obtain ⟨σ,hσ,hσp,hσEq⟩ := SKFock.actual_original_groundMixture_stieltjes (SKFock.cutoffGrid n)
      (SKFock.cutoffGrid_pos n) Γ (SKFock.oscillatorCoupling (τ : Measure ℝ) n)
      c.basis c.energy c.vec c.vec_exact c.eigen c.i₀ c.minimizing
    refine ⟨σ,hσ,hσp,?_⟩
    intro z hz
    have h := SKFock.actual_mix_spin_measure_axis (SKFock.cutoffGrid n)
      (SKFock.cutoffGrid_pos n) Γ (SKFock.oscillatorCoupling (τ : Measure ℝ) n)
      c.basis c.energy c.vec c.vec_exact c.eigen c.i₀ c.minimizing z hz
    change R n z=_ at h
    rw [h]
    exact hσEq z hz
  choose σ hσ hσpos hσrep using hRep
  let ρ (n : ℕ) : FiniteMeasure ℝ := ⟨σ (φ (n+N)),hσ (φ (n+N))⟩
  let B : ℝ≥0 := Real.toNNReal (2/S 0)
  have hB (n : ℕ) : (ρ n).mass≤B := by
    have ha := hN' (n+N) (by omega)
    have hap : 0<A (φ (n+N)) 0 := (show 0<S 0/2 by positivity).trans ha
    have := hσ (φ (n+N))
    have hb := SKFock.original_cutoff_static_mass (σ (φ (n+N))) (hσpos _) _ _ (hRnn _) hap
      (hσrep _ 0 le_rfl)
    have hbound : 1/A (φ (n+N)) 0≤2/S 0 := by
      rw [show 2/S 0=1/(S 0/2) by ring]
      exact one_div_le_one_div_of_le (by positivity) ha.le
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (by positivity)]
    have hm := congrArg ENNReal.toReal (FiniteMeasure.ennreal_mass (μ:=ρ n))
    rw [ENNReal.coe_toReal] at hm
    exact hm.trans_le (hb.trans hbound)
  have hF (z : ℝ) (hz : 0<z) :
      Tendsto (fun n=>∫ w,w^2/(w^2+z) ∂(ρ n : Measure ℝ)) atTop (𝓝 (F z)) := by
    have hh := (hR z hz).div (tendsto_const_nhds.add ((hR z hz).mul (hA z hz.le)))
      (show 1+S z*S z≠0 by nlinarith only [sq_nonneg (S z)])
    refine (hh.comp (tendsto_add_atTop_nat N)).congr ?_
    intro n
    exact hσrep _ z hz.le
  have hInf : Tendsto F atTop (𝓝 0) := by
    have h := SKFock.selfBathAxis_at_infty (τ : Measure ℝ) hp hχ
    have hh := h.div (tendsto_const_nhds.add (h.mul h)) (by norm_num : (1:ℝ)+0*0≠0)
    change Tendsto (fun z=>S z/(1+S z*S z)) atTop (𝓝 (0/(1+(0:ℝ)*0))) at hh
    simpa only [mul_zero,add_zero,zero_div] using hh
  have hStatic : Tendsto (fun n=>F (SKFock.zeroClock n)) atTop (𝓝 (F 0)) := by
    have h := SKFock.selfBathAxis_at_zero (τ : Measure ℝ) hp hχ
    exact h.div (tendsto_const_nhds.add (h.mul h)) (show 1+S 0*S 0≠0 by nlinarith only [sq_nonneg (S 0)])
  obtain ⟨σ₀,hσ₀,hp₀,hEq₀⟩ := SKFock.cutoff_stieltjes_all_axis ρ B hB F hF hInf hStatic
  exact ⟨σ₀,hσ₀,hp₀,fun z hz=>by simpa only [F,S,pow_two] using hEq₀ z hz⟩

end SKCold
end
#print axioms SKCold.physical_fixedPoint_proper_stieltjes_of_marked_fock
