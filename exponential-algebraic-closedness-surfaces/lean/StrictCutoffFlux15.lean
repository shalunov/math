module
public import StrictProductCut15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric Matrix
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

theorem cRad_fderiv (e : ℝ) (t v : ℂ) :
    fderiv ℝ (cRad e) t v = (fderiv ℝ (radialCut e) t v : ℂ) := by
  have a := (Complex.ofRealCLM.hasFDerivAt.comp t
    ((radialCut_c1 e).differentiable (by simp) t).hasFDerivAt).fderiv
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) a

theorem wholeCut_dZ_support {e : ℝ} (ep : 0 < e) {t : Vec (d+1)} {j : Fin (d+1)}
    (h : dZ (wholeCut e) t (axis j) ≠ 0) : t j ∈ cutoffRing e ∧ Torus t := by
  rw [wholeCut_wirtinger] at h
  have ring : t j ∈ cutoffRing e := by
    by_contra bad
    apply h
    simp [cRad_fderiv,radialCut_fderiv_outside ep _ bad]
  refine ⟨ring, j.succAboveCases (norm_pos_iff.mp (ep.trans_le ring.1)) ?_⟩
  intro a nz
  have p := Finset.prod_ne_zero_iff.mp ((mul_ne_zero_iff.mp h).2) a (Finset.mem_univ a)
  apply p
  change ((radialCut e _ : ℝ) : ℂ) = 0
  rw [radialCut_low ep _ (by rw [nz,norm_zero]; exact ep.le), Complex.ofReal_zero]

theorem wholeCut_dZ_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ e : ℝ, 0 < e → ∀ (t : Vec (d+1)) j,
    ‖dZ (wholeCut e) t (axis j)‖ ≤ A/e := by
  obtain ⟨A,ap,b⟩ := radialCut_uniform
  refine ⟨A,ap,?_⟩
  intro e ep t j
  rw [wholeCut_wirtinger,norm_mul]
  have p := wholeCut_norm_le e (j.removeNth t)
  change ‖∏ a, cRad e (t (j.succAbove a))‖ ≤ 1 at p
  apply (mul_le_of_le_one_right (norm_nonneg _) p).trans
  rw [norm_div]
  have d1 := b e ep (t j) 1
  have di := b e ep (t j) Complex.I
  simp only [norm_one,Complex.norm_I,mul_one] at d1 di
  have b0 := norm_sub_le (fderiv ℝ (cRad e) (t j) 1) (Complex.I * fderiv ℝ (cRad e) (t j) Complex.I)
  rw [norm_mul,Complex.norm_I,one_mul,cRad_fderiv,cRad_fderiv,Complex.norm_real,Complex.norm_real] at b0
  simpa using (show ‖fderiv ℝ (cRad e) (t j) 1 - Complex.I * fderiv ℝ (cRad e) (t j) Complex.I‖ / 2 ≤ A/e from
    (div_le_iff₀ (by norm_num : 0 < (2:ℝ))).mpr (by rw [cRad_fderiv,cRad_fderiv]; linarith))

/-- The actual smooth product cutoff has vanishing integrated normal-boundary
error, uniformly for bounded chart weights supported on the chosen chart. -/
theorem cutoff_flux_vanishes (P : Matrix (Fin (d+1)) (Fin n) ℂ)
    (C : Rows n (d+1)) (u : Fin n → Vec (d+1) → ℂ)
    (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (zero : ∀ᶠ z in 𝓝 (0:Vec (d+1)), ∀ j, z j=0 →
      (∀ k, k ≠ j → z k ≠ 0) → normedVolume P C u z = 0) (j : Fin (d+1)) :
    ∃ U ∈ 𝓝 (0:Vec (d+1)), ∀ (b : ℝ → Vec (d+1) → ℂ),
    (∀ e t, b e t ≠ 0 → t ∈ U ∧ ‖b e t‖ ≤ 1) →
    Tendsto (fun e : ℝ => ∫ y, (∫ z in cutoffRing e,
      (b e (j.insertNth z y) * dZ (wholeCut e) (j.insertNth z y) (axis j)) *
      cofactorFlux P (chartMonomial C u) axis j (j.insertNth z y)) ∂(tangentialMeasure d))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U,hU,K,kp,bound⟩ := actual_normal_annulus_error P C u an nz zero j
  obtain ⟨A,ap,da⟩ := wholeCut_dZ_bound (d:=d)
  refine ⟨U,hU,?_⟩; intro b hb
  apply squeeze_zero_norm' (a:=fun e : ℝ => K*A*(e*(1+|Real.log e|)))
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)), eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with e ep es
    apply bound e A ep (by linarith) ap (fun t => b e t * dZ (wholeCut e) t (axis j))
    intro t nz
    obtain ⟨wb,wd⟩ := mul_ne_zero_iff.mp nz
    refine ⟨(hb e t wb).1,(wholeCut_dZ_support ep wd).2,?_⟩
    apply (norm_mul ..).le.trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb e t wb).2).trans (da e ep t j)
  · simpa using cutoff_error_rate.const_mul (K*A)

end EAC.ResultI.StrictCone
end
