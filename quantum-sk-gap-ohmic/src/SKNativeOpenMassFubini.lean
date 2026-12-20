module
public import SKNativeOpenTimeShift
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

def orderedTri (τ : Measure ℝ) (D : ℝ×ℝ→ℝ) (A : ℝ→ℝ) (G : ℝ×ℝ→ℝ) (t : ℝ) : ℝ :=
  ∫ q,D q*(A q.1*G (q.2,t)) ∂(τ.prod τ)

private theorem orderedTri_Fubini_integrable {τ : Measure ℝ} [IsFiniteMeasure τ]
    {D : ℝ×ℝ→ℝ} {A : ℝ→ℝ} {G : ℝ×ℝ→ℝ} {d : ℝ}
    (hD : Measurable D) (hA : Measurable A) (hG : Measurable G)
    (hDb : ∀ q,0≤D q ∧ D q≤d) (hAb : ∀ t,0≤A t ∧ A t≤1)
    (hGb : ∀ q,0≤G q ∧ G q≤1) :
    Integrable (fun p : ℝ×(ℝ×ℝ)=>D p.2*(A p.2.1*G (p.2.2,p.1))) (τ.prod (τ.prod τ)) := by
  have hm : Measurable (fun p : ℝ×(ℝ×ℝ)=>D p.2*(A p.2.1*G (p.2.2,p.1))) :=
    (hD.comp measurable_snd).mul ((hA.comp (measurable_fst.comp measurable_snd)).mul
      (hG.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
  refine (integrable_const d).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p=>?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hDb p.2).1
    (mul_nonneg (hAb p.2.1).1 (hGb (p.2.2,p.1)).1))]
  exact (mul_le_of_le_one_right (hDb p.2).1
    (mul_le_one₀ (hAb p.2.1).2 (hGb (p.2.2,p.1)).1 (hGb (p.2.2,p.1)).2)).trans (hDb p.2).2

theorem orderedTri_integrable {τ : Measure ℝ} [IsFiniteMeasure τ]
    {D : ℝ×ℝ→ℝ} {A : ℝ→ℝ} {G : ℝ×ℝ→ℝ} {d : ℝ}
    (hD : Measurable D) (hA : Measurable A) (hG : Measurable G)
    (hDb : ∀ q,0≤D q ∧ D q≤d) (hAb : ∀ t,0≤A t ∧ A t≤1)
    (hGb : ∀ q,0≤G q ∧ G q≤1) :
    Integrable (orderedTri τ D A G) τ :=
  (orderedTri_Fubini_integrable hD hA hG hDb hAb hGb).integral_prod_left

/-- Integration preserves the actual old×new product. The newer row
is integrated against its own full mass, not replaced by a common
majorant or by the older/newer supremum squared. -/
theorem orderedTri_integral_le {τ : Measure ℝ} [IsFiniteMeasure τ]
    {D : ℝ×ℝ→ℝ} {A : ℝ→ℝ} {G : ℝ×ℝ→ℝ} {d L M : ℝ}
    (hD : Measurable D) (hA : Measurable A) (hG : Measurable G)
    (hDb : ∀ q,0≤D q ∧ D q≤d) (hAb : ∀ t,0≤A t ∧ A t≤1)
    (hGb : ∀ q,0≤G q ∧ G q≤1) (_hL : 0≤L) (hM : 0≤M)
    (hDrow : ∀ u,(∫ v,D (u,v) ∂τ)≤L)
    (hGrow : ∀ v,(∫ t,G (v,t) ∂τ)≤M) :
    (∫ t,orderedTri τ D A G t ∂τ)≤M*(∫ u,A u ∂τ)*L := by
  have hF := orderedTri_Fubini_integrable (τ:=τ) hD hA hG hDb hAb hGb
  have hAD : Measurable (fun q : ℝ×ℝ=>D q*(A q.1*M)) :=
    hD.mul (((hA.comp measurable_fst).mul_const M))
  have hI : Integrable (fun q=>D q*(A q.1*M)) (τ.prod τ) := by
    refine (integrable_const (d*M)).mono' hAD.aestronglyMeasurable (Eventually.of_forall fun q=>?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hDb q).1 (mul_nonneg (hAb q.1).1 hM))]
    calc
      D q*(A q.1*M) ≤ d*(A q.1*M) := mul_le_mul_of_nonneg_right (hDb q).2 (mul_nonneg (hAb q.1).1 hM)
      _ ≤ d*M := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (hAb q.1).2 hM).trans_eq (one_mul _))
        ((hDb q).1.trans (hDb q).2)
  have hIntA : Integrable A τ :=
    (integrable_const (1:ℝ)).mono' hA.aestronglyMeasurable (Eventually.of_forall fun u=>by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hAb u).1] using (hAb u).2)
  unfold orderedTri
  rw [integral_integral_swap hF]
  calc
    _ ≤ ∫ q,D q*(A q.1*M) ∂(τ.prod τ) := by
      apply integral_mono hF.integral_prod_right hI
      intro q
      change (∫ t,D q*(A q.1*G (q.2,t)) ∂τ)≤D q*(A q.1*M)
      simp_rw [←mul_assoc,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hGrow q.2) (mul_nonneg (hDb q).1 (hAb q.1).1)
    _ = ∫ u,(A u*M)*(∫ v,D (u,v) ∂τ) ∂τ := by
      rw [integral_prod _ hI]
      apply integral_congr_ae
      refine Eventually.of_forall fun u=>?_
      change (∫ v,D (u,v)*(A u*M) ∂τ)=(A u*M)*(∫ v,D (u,v) ∂τ)
      rw [integral_mul_const, mul_comm (A u*M)]
    _ ≤ ∫ u,(A u*M)*L ∂τ := by
      have hJ : Integrable (fun u=>(A u*M)*L) τ := (hIntA.mul_const M).mul_const L
      apply integral_mono (by
        have hp := hI.integral_prod_left
        simp_rw [integral_mul_const] at hp
        exact hp.congr (Eventually.of_forall fun u=>mul_comm _ _)) hJ
      intro u
      exact mul_le_mul_of_nonneg_left (hDrow u) (mul_nonneg (hAb u).1 hM)
    _ = _ := by
      simp only [integral_mul_const]
      ring

end SKCold
end
#print axioms SKCold.orderedTri_integrable
#print axioms SKCold.orderedTri_integral_le
