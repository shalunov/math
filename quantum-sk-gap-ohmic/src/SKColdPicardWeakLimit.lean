module
public import SKColdPhysicalPicardSpectrum
public import SKWardPassage
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal
namespace SKCold

/-- Tightness of normalized real frequency laws by the uniform *physical*
second moment. No compact support and no provisional zero-mass limit. -/
theorem physicalPicard_ward_tight {Γ : ℝ} (u : ℕ→ProbabilityMeasure ℝ)
    (hWard : ∀ n,SK.wardMass (u n)≤ENNReal.ofReal (4*Γ^2)) :
    IsTightMeasureSet (range fun n => (u n : Measure ℝ)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hTop : ε=∞
  · exact ⟨Icc 0 0,isCompact_Icc,fun _ _=>hTop.symm ▸ le_top⟩
  have he : 0<ε.toReal := ENNReal.toReal_pos hε.ne' hTop
  let M : ℝ := 4*Γ^2
  have hM : 0≤M := by dsimp [M]; positivity
  let D := M/ε.toReal
  have hD : 0≤D := div_nonneg hM he.le
  let R := D+1
  have hR : 0<R := by dsimp [R]; linarith
  have hRD : D≤R^2 := by
    dsimp [R]
    nlinarith [sq_nonneg D]
  have hRM : M≤R^2*ε.toReal := by
    apply (div_le_iff₀ he).mp
    exact hRD
  refine ⟨Icc (-R) R,isCompact_Icc,?_⟩
  rintro v ⟨n,rfl⟩
  let A : Set ℝ := (Icc (-R) R)ᶜ
  have hA : MeasurableSet A := measurableSet_Icc.compl
  have hMul : ENNReal.ofReal (R^2)*(u n : Measure ℝ) A≤SK.wardMass (u n) := by
    calc
      _ = ∫⁻ w in A,ENNReal.ofReal (R^2) ∂(u n : Measure ℝ) := by
        rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ ∫⁻ w in A,ENNReal.ofReal (w^2) ∂(u n : Measure ℝ) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA] with w hw
        apply ENNReal.ofReal_le_ofReal
        have hn : ¬ |w|≤R := fun hh=>hw (abs_le.mp hh)
        have ha : R≤|w| := (lt_of_not_ge hn).le
        nlinarith [sq_abs w, mul_nonneg (sub_nonneg.mpr ha) (add_nonneg (abs_nonneg w) hR.le)]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  change (u n : Measure ℝ) A≤ε
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity : 0<R^2)).ne'
    ENNReal.ofReal_ne_top).mp
  refine hMul.trans ((hWard n).trans ?_)
  rw [←ENNReal.ofReal_toReal hTop,←ENNReal.ofReal_mul (sq_nonneg R)]
  exact ENNReal.ofReal_le_ofReal hRM

private def nonnegativeLaplaceBCF (t : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun w=>Real.exp (-(max w 0)*|t|),by fun_prop⟩ 2
    (fun x y=>by
      change dist (Real.exp (-(max x 0)*|t|)) (Real.exp (-(max y 0)*|t|))≤2
      have hU (w : ℝ) : Real.exp (-(max w 0)*|t|)≤1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (le_max_right w 0)) (abs_nonneg t))
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (Real.exp_pos _).le,abs_of_nonneg (Real.exp_pos _).le]
        linarith [hU x,hU y]))

private theorem nonnegativeLaplaceBCF_eq_line (ν : ProbabilityMeasure ℝ)
    (hn : SK.NonnegFreq ν) (t : ℝ) :
    (∫ w,nonnegativeLaplaceBCF t w ∂(ν : Measure ℝ))=Passive.line (ν : Measure ℝ) t := by
  unfold Passive.line
  apply integral_congr_ae
  filter_upwards [hn] with w hw
  change Real.exp (-(max w 0)*|t|)=Real.exp (-w*|t|)
  rw [max_eq_left hw]

private theorem nonnegativeFreq_closed {u : ℕ→ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hLim : Tendsto u atTop (𝓝 ν)) (hP : ∀ n,SK.NonnegFreq (u n)) :
    SK.NonnegFreq ν := by
  have hz (n : ℕ) : (u n : Measure ℝ) (Iio (0:ℝ))=0 := by
    have h := ae_iff.mp (hP n)
    simpa only [not_le,Set.Iio] using h
  have he := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hLim (isOpen_Iio (a:=(0:ℝ)))
  have hh : (ν : Measure ℝ) (Iio (0:ℝ))≤0 := by
    simpa only [hz,liminf_const] using he
  apply ae_iff.mpr
  simpa only [not_le,Set.Iio] using le_antisymm hh zero_le

/-- Normalized physical spectral stock is closed under pointwise lag
convergence at a fixed Ward cap. The selected law is a true probability
weak subsequential limit on real finite frequencies. -/
theorem physicalPicardSpectrum_of_pointwise_limit {Γ : ℝ} {G : ℕ→ℝ→ℝ} {C : ℝ→ℝ}
    (u : ∀ n,PhysicalPicardSpectrum Γ (G n))
    (hL : ∀ t,Tendsto (fun n=>G n t) atTop (𝓝 (C t))) :
    ∃ (s : PhysicalPicardSpectrum Γ C) (φ : ℕ→ℕ), StrictMono φ ∧
      Tendsto (fun j=>(u (φ j)).law) atTop (𝓝 s.law) := by
  let v (n : ℕ) := (u n).law
  have hT := physicalPicard_ward_tight v (fun n=>(u n).ward)
  have hK : IsCompact (closure (range v)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply hT.subset
    rintro w ⟨m,⟨n,rfl⟩,rfl⟩
    exact mem_range_self n
  obtain ⟨ν,hν,φ,hφ,hWeak⟩ := hK.isSeqCompact (fun n => subset_closure (mem_range_self n))
  have hP : SK.NonnegFreq ν := nonnegativeFreq_closed hWeak (fun n=>(u (φ n)).nonneg)
  have hW := SK.ward_closed hWeak (fun n=>(u (φ n)).ward)
  refine ⟨⟨ν,hP,hW,?_⟩,φ,hφ,hWeak⟩
  intro t
  have hC := (hL t).comp hφ.tendsto_atTop
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) (nonnegativeLaplaceBCF t)
  rw [nonnegativeLaplaceBCF_eq_line ν hP t] at ht
  have he : Tendsto (fun j=>G (φ j) t) atTop (𝓝 (Passive.line (ν : Measure ℝ) t)) := by
    apply ht.congr
    intro j
    exact (nonnegativeLaplaceBCF_eq_line (u (φ j)).law (u (φ j)).nonneg t).trans ((u (φ j)).lag t).symm
  exact tendsto_nhds_unique hC he

end SKCold
end
#print axioms SKCold.physicalPicard_ward_tight
#print axioms SKCold.physicalPicardSpectrum_of_pointwise_limit
