module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace SKFock

open Filter MeasureTheory
open scoped Topology

/-- The exactly time-integrated triple of the fixed physical bath input
and its spin response. The two copies of B enter with the same bath K. -/
noncomputable def cubicWardTriple (K G : ℝ→ℝ) : ℝ :=
  ∫ p : ℝ×ℝ,K p.1*K p.2*G (p.1-p.2) ∂(volume.prod volume)

private theorem cubicTriple_integrable {K G : ℝ→ℝ} (hK : Integrable K)
    (hG : Measurable G) (hB : ∀ t,|G t|≤1) :
    Integrable (fun p : ℝ×ℝ=>K p.1*K p.2*G (p.1-p.2)) (volume.prod volume) := by
  have hA : Integrable (fun p : ℝ×ℝ=>|K p.1| * |K p.2|) (volume.prod volume) :=
    hK.abs.mul_prod hK.abs
  have hM : AEStronglyMeasurable (fun p : ℝ×ℝ=>K p.1*K p.2*G (p.1-p.2))
      (volume.prod volume) :=
    (hK.aestronglyMeasurable.comp_fst.mul hK.aestronglyMeasurable.comp_snd).mul
      (hG.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  refine hA.mono' hM (ae_of_all _ (fun p=>?_))
  change ‖K p.1*K p.2*G (p.1-p.2)‖≤|K p.1| * |K p.2|
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hB _)

theorem cubicWardTriple_iterated {K G : ℝ→ℝ} (hK : Integrable K)
    (hG : Measurable G) (hB : ∀ t,|G t|≤1) :
    cubicWardTriple K G=∫ t,∫ u,K t*K u*G (t-u) := by
  exact integral_prod _ (cubicTriple_integrable hK hG hB)

/-- Two-variable dominated passage for the true physical triple. For the
cold fixed finite bath, use centered periodic K_β with its verified
integrable exponential envelope; for the mode cutoff limit, use 0≤K_n≤K.
The converging spin response is kept as a separate actual argument. -/
theorem cubicWardTriple_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (K G : ι→ℝ→ℝ) (k g W : ℝ→ℝ)
    (hW : Integrable W) (hW₀ : ∀ t,0≤W t)
    (hKm : ∀ n,Measurable (K n)) (hGm : ∀ n,Measurable (G n))
    (hB : ∀ᶠ n in l,∀ t,|K n t|≤W t ∧ |G n t|≤1)
    (hk : ∀ t,Tendsto (fun n=>K n t) l (𝓝 (k t)))
    (hg : ∀ t,Tendsto (fun n=>G n t) l (𝓝 (g t))) :
    Tendsto (fun n=>cubicWardTriple (K n) (G n)) l (𝓝 (cubicWardTriple k g)) := by
  unfold cubicWardTriple
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ×ℝ=>W p.1*W p.2)
  · exact .of_forall (fun n=>(((hKm n).comp measurable_fst).mul
      ((hKm n).comp measurable_snd)).mul ((hGm n).comp (measurable_fst.sub measurable_snd))
        |>.aestronglyMeasurable)
  · filter_upwards [hB] with n hn
    exact ae_of_all _ (fun p=>by
      change ‖K n p.1*K n p.2*G n (p.1-p.2)‖≤W p.1*W p.2
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      calc
        _ ≤ |K n p.1| * |K n p.2| :=
          mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hn _).2
        _ ≤ _ := mul_le_mul (hn _).1 (hn _).1 (abs_nonneg _) (hW₀ _))
  · exact hW.mul_prod hW
  · exact ae_of_all _ (fun p=>((hk p.1).mul (hk p.2)).mul (hg (p.1-p.2)))

/-- This is the source's other printed notation for T, using ordinary
time Lebesgue measure and true evenness of the same response. -/
theorem cubicWardTriple_even_convolution (C : ℝ→ℝ) (hI : Integrable C)
    (hM : Measurable C) (hEven : Function.Even C) (hB : ∀ t,|C t|≤1) :
    cubicWardTriple C C=∫ t,C t*(∫ u,C u*C (-t-u)) := by
  rw [cubicWardTriple_iterated hI hM hB]
  apply integral_congr_ae
  exact ae_of_all _ (fun t=>by
    change (∫ u,C t*C u*C (t-u))=C t*(∫ u,C u*C (-t-u))
    simp_rw [mul_assoc,integral_const_mul]
    congr 1
    calc
      _ = ∫ u,C (-u)*C (t-(-u)) :=
        (integral_neg_eq_self (f:=fun u=>C u*C (t-u)) (μ:=volume)).symm
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ (fun u=>by
          change C (-u)*C (t-(-u))=C u*C (-t-u)
          rw [hEven u,show -t-u= -(t-(-u)) by ring,hEven (t-(-u))]))

end SKFock

#print axioms SKFock.cubicWardTriple_tendsto

#print axioms SKFock.cubicWardTriple_even_convolution
