module

public import Minkowski50.Radial
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}

abbrev Sph (n : ℕ) := sphere (0:Euc n) 1
def area (n : ℕ) : Measure (Sph n) := (volume : Measure (Euc n)).toSphere
instance finiteArea (n : ℕ) : IsFiniteMeasure (area n) := by unfold area; infer_instance
lemma normS {n : ℕ} (y : Sph n) : ‖(y:Euc n)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
lemma area_total (hn : 0 < n) : (area n).real univ = (n:ℝ)*ballV n := by
  rw [area,Measure.toSphere_real_apply_univ,finrank_euclideanSpace,Fintype.card_fin,volume_unit hn]

lemma integral_polar (hn : 0 < n) (F : Euc n → ℝ) :
    (∫ x, F x) = ∫ p : Sph n × Ioi (0:ℝ), F ((p.2:ℝ) • (p.1:Euc n))
      ∂(area n).prod (Measure.volumeIoiPow (n-1)) := by
  have : NeZero n := ⟨hn.ne'⟩
  let μ := (volume : Measure (Euc n))
  let e := homeomorphUnitSphereProd (Euc n)
  have hp := μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace,Fintype.card_fin] at hp
  have h := hp.integral_comp e.measurableEmbedding
    (fun p => F (e.symm p : Euc n))
  simp only [e,Homeomorph.symm_apply_apply] at h
  rw [integral_subtype_comap (measurableSet_singleton _).compl F,restrict_compl_singleton] at h
  exact h

lemma monomial_weight (hn : 0 < n) (j : ℕ) :
    (∫ r : Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun x => x^j) (r:ℝ)
      ∂Measure.volumeIoiPow (n-1)) = 1/((n:ℝ)+j) := by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi (fun x => Real.toNNReal (x^(n-1)) •
      (Iio (1:ℝ)).indicator (fun x => x^j) x)]
  calc
    _ = ∫ r in Ioi (0:ℝ), (Iio (1:ℝ)).indicator (fun x => x^(n-1+j)) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [NNReal.smul_def,coe_toNNReal _ (pow_nonneg (mem_Ioi.mp hr).le _),smul_eq_mul]
      simp only [Set.indicator,pow_add]
      split <;> simp
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,integral_pow,one_pow,zero_pow (by omega),
        sub_zero,Nat.cast_add,Nat.cast_sub hn,Nat.cast_one]
      ring

lemma sph_mono (hn : 0 < n) (v : Euc n) (j : ℕ) :
    (∫ y : Sph n, ⟪v,(y:Euc n)⟫^j ∂area n) =
    ((n:ℝ)+j) * (∫ x in ball (0 : Euc n) 1, ⟪v,x⟫^j) := by
  rw [← integral_indicator measurableSet_ball,integral_polar hn]
  have h : (fun p : Sph n × Ioi (0:ℝ) => (ball (0:Euc n) 1).indicator
      (fun x => ⟪v,x⟫^j) ((p.2:ℝ) • (p.1:Euc n))) = (fun p =>
        ⟪v,(p.1:Euc n)⟫^j * (Iio (1:ℝ)).indicator (fun x => x^j) (p.2:ℝ)) := by
    funext p
    have hr := mem_Ioi.mp p.2.property
    simp only [Set.indicator,mem_ball,dist_zero_right,norm_smul,normS,Real.norm_eq_abs,
      abs_of_pos hr,mul_one,mem_Iio,real_inner_smul_right,mul_pow]
    split <;> ring
  rw [h,integral_prod_mul (fun y : Sph n => ⟪v,(y:Euc n)⟫^j)
    (fun r : Ioi (0:ℝ) => (Iio (1:ℝ)).indicator (fun x => x^j) (r:ℝ)),monomial_weight hn]
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp

end Inhomogeneous
end
