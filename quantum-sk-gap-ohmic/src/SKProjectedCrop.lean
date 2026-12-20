module
public import SKProjectedOriginalBond
public import SKProjectedLogFloor
public import SKTestedVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {Ω J : Type} [MeasurableSpace Ω] [Fintype J]

/-- Condition the exact path product measure on a measurable crop
of positive mass, without reweighting its relative path probabilities. -/
def cropLaw (μ : Measure Ω) (S : Set Ω) : Measure Ω :=
  (μ S)⁻¹ • μ.restrict S

theorem cropLaw_prob (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : μ S ≠ 0) : IsProbabilityMeasure (cropLaw μ S) := by
  constructor
  simp [cropLaw,Measure.smul_apply,ENNReal.inv_mul_cancel hS (measure_ne_top _ _)]

theorem cropLaw_ae (μ : Measure Ω) {S : Set Ω} (hS : MeasurableSet S) :
    ∀ᵐ x ∂cropLaw μ S, x∈S := by
  rw [ae_iff]
  change cropLaw μ S Sᶜ = 0
  rw [cropLaw,Measure.smul_apply,Measure.restrict_apply hS.compl,Set.compl_inter_self,measure_empty]
  simp

/-- Conditional two-copy second moment on the actual crop. The
bound is K/p, not K/p²: the first crop is preserved and only
the second crop is discarded inside the conditional integral. -/
theorem crop_second (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) (hp : μ S ≠ 0)
    {F : J→Ω→ℝ} (hF : ∀ j,Tame (F j)) {K : ℝ}
    (hK : ∀ x∈S,(∫ y,Real.exp (rowDot F x y) ∂μ)≤K) :
    (∫ g,rowMass (cropLaw μ S) F g ^ 2 ∂white J) ≤ K/μ.real S := by
  have := cropLaw_prob μ hp
  rw [(row_mass_second (μ:=cropLaw μ S) hF).2]
  unfold expoZ
  rw [integral_prod _ (tame_int (tame_exp (dot_tame hF)))]
  calc
    _ ≤ ∫ _ : Ω,K/μ.real S ∂cropLaw μ S := ?_
    _ = _ := by rw [integral_const,probReal_univ,one_smul]
  apply integral_mono_ae
  · exact (tame_int (tame_exp (dot_tame hF))).integral_prod_left
  · exact integrable_const _
  · filter_upwards [cropLaw_ae μ hS] with x hx
    change (∫ y,Real.exp (rowDot F x y) ∂cropLaw μ S)≤K/μ.real S
    rw [cropLaw,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
    have hi : Integrable (fun y=>Real.exp (rowDot F x y)) μ := by
      apply tame_int
      have e := tame_exp (dot_tame hF)
      exact ⟨e.1.comp (measurable_const.prodMk measurable_id), e.2.imp (fun b hb y=>hb (x,y))⟩
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (measureReal_nonneg))
    exact (setIntegral_le_integral hi (Eventually.of_forall fun _=>Real.exp_nonneg _)).trans (hK x hx)

/-- A finite n quenched log floor on the exact crop for the projected
original ordered-bond SK score. Assumptions apply to the actual iid
one-site law supplied here; no product overlap MGF is assumed. -/
theorem projected_original_crop_floor {P I : Type} [MeasurableSpace P] [Fintype I]
    (ν : Measure P) [IsProbabilityMeasure ν] {n : ℕ} (hn : 0<n) (β : ℝ)
    (φ : P→I→ℝ) (hφ : Measurable φ) (hc : ∀ p v,|φ p v|≤1)
    (S : Set (Fin n→P)) (hS : MeasurableSet S) (hp : (iidPaths ν n) S ≠ 0)
    {d D : ℝ} (hd : 0≤d) (hθ : β^2*d*D<1)
    (hs : ∀ w : I→ℝ,(∫ y,Real.exp (∑ v,w v*φ y v) ∂ν)≤Real.exp (d/2*(∑ v,(w v)^2)))
    (hx : ∀ x∈S, ∀ w : I→ℝ,
      (∑ i,(∑ u,φ (x i) u*w u)^2)≤(n:ℝ)*D*(∑ u,(w u)^2)) :
    let K := ∫ g : (I×I)→ℝ,Real.exp ((β^2*d*D)/2*(∑ j,(g j)^2)) ∂white (I×I);
    let p := (iidPaths ν n).real S;
    let R := |β/Real.sqrt (2*n)| * (Fintype.card I:ℝ);
    -Real.log 2-Real.sqrt (4*(K/p)*(2*∑ _ : Bond n,R^2)) ≤
      wickValue (cropLaw (iidPaths ν n) S) (fun _=>0) (projectedBond β φ) := by
  dsimp only
  let μ := cropLaw (iidPaths ν n) S
  have : IsProbabilityMeasure μ := cropLaw_prob (iidPaths ν n) hp
  let F := projectedBond (n:=n) β φ
  let R := |β/Real.sqrt (2*n)| * (Fintype.card I:ℝ)
  let K := ∫ g : (I×I)→ℝ,Real.exp ((β^2*d*D)/2*(∑ j,(g j)^2)) ∂white (I×I)
  let C := K / (iidPaths ν n).real S
  let V := 2*∑ _ : Bond n,R^2
  change -Real.log 2-Real.sqrt (4*C*V)≤wickValue μ (fun _=>0) F
  have hF : ∀ e,Tame (F e) := projected_bond_tame hφ hc β
  have hBound : ∀ e z, |F e z| ≤ R := by
    intro e z
    change |projectedBond β φ e z| ≤ R
    rw [projectedBond,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum (g:=fun _=>1) (fun v _=>?_)).trans_eq ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hc _ v)).trans (hc _ v)
    · simp
  have hC : 0<C := by
    have hK : 0<K := by
      unfold K
      rw [integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun _=>Real.exp_nonneg _)
        (whiteQuadratic_int (ι:=I) hθ)]
      simp [Function.support,Real.exp_ne_zero]
    exact div_pos hK ((ENNReal.toReal_pos_iff).mpr ⟨pos_iff_ne_zero.mpr hp,lt_top_iff_ne_top.mpr (measure_ne_top _ _)⟩)
  have hV : 0≤V := by unfold V; positivity
  have ha := row_mass_mean (μ:=μ) hF
  have h₂ := row_mass_second (μ:=μ) hF
  have hM : Measurable (rowMass μ F) := g_z_m μ (tame_const 0) hF 1 (renorm 1)
  have hSnd : (∫ g,rowMass μ F g^2 ∂white (Bond n))≤C :=
    crop_second (iidPaths ν n) hS hp hF (fun x hm=>
      projected_original_conditional ν hn β φ hφ hc x hd hθ hs (hx x hm))
  have hLs := score_ltwo (μ:=μ) (tame_const (0:ℝ)) hF (renorm 1)
  have hVar : Integrable (fun g=>(Real.log (rowMass μ F g)-
      (∫ w,Real.log (rowMass μ F w) ∂white (Bond n)))^2) (white (Bond n)) := by
    exact (memLp_two_iff_integrable_sq (hLs.sub (memLp_const _)).aestronglyMeasurable).mp
      (hLs.sub (memLp_const _))
  have hVarCap := loaded_variance (μ:=μ) (R:=fun _=>R)
    (tame_const (0:ℝ)) hF (renorm 1) hBound
  exact normalized_log_floor (white (Bond n)) hM ha.1 h₂.1 ha.2 hC hV hSnd hVar hVarCap

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.cropLaw_prob
#print axioms SK.ProjectedOverlap.cropLaw_ae
#print axioms SK.ProjectedOverlap.crop_second
#print axioms SK.ProjectedOverlap.projected_original_crop_floor
