module

public import Minkowski50.Surface
public import Minkowski50.WaveProof
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50ProjectMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50ProjectHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50ProjectProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
variable {n : ℕ}
variable {d m : ℕ}

def pad (h : d ≤ n) (v : Euc d) : Euc n :=
  ∑ i, EuclideanSpace.single (Fin.castLE h i) (v i)

lemma pad_inner (h : d ≤ n) (v : Euc d) (y : Euc n) :
    ⟪pad h v,y⟫ = ∑ i, v i * y (Fin.castLE h i) := by
  simp [pad,sum_inner,EuclideanSpace.inner_single_left]

lemma pad_coord (h : d ≤ n) (v : Euc d) (j : Fin d) :
    pad h v (Fin.castLE h j) = v j := by
  simp [pad,Pi.single_apply,(Fin.castLE_injective h).eq_iff]

lemma pad_norm (h : d ≤ n) (v : Euc d) : ‖pad h v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq,pad_inner,EuclideanSpace.real_norm_sq_eq]
  simp [pad_coord,pow_two]

def projS (h : d ≤ n+3) (R : ℝ) (y : Sph (n+3)) : Vec d :=
  fun i => R*(y:Euc (n+3)) (Fin.castLE h i)

lemma cont_projS (h : d ≤ n+3) (R : ℝ) : Continuous (projS h R) := by
  unfold projS
  fun_prop

lemma projS_inner (h : d ≤ n+3) (R : ℝ) (v : Euc d) (y : Sph (n+3)) :
    ⟪v,WithLp.toLp 2 (projS h R y)⟫ = R * ⟪pad h v,(y:Euc (n+3))⟫ := by
  rw [PiLp.inner_apply,pad_inner,Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Real.inner_apply]
  change v i * (R*(y:Euc (n+3)) (Fin.castLE h i)) = _
  ring

lemma projS_moment (h : d ≤ n+3) (R : ℝ) :
    (∫ y : Sph (n+3), squared (projS h R y) ∂surface n) = d*R^2/((n+3:ℕ):ℝ) := by
  have hi : ∀ i ∈ (univ : Finset (Fin d)),
      Integrable (fun y : Sph (n+3) => projS h R y i ^ 2) (surface n) :=
    fun i _ => (show Continuous _ by unfold projS; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold squared
  rw [integral_finsetSum _ hi]
  simp only [projS,mul_pow,integral_const_mul,surface_sq,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv,mul_assoc]

def soffset (A : Mat d) (h : d ≤ n+3) (R : ℝ) (y : Sph (n+3)) : Tor d :=
  circle (A⁻¹ *ᵥ projS h R y)

lemma cont_soffset (A : Mat d) (h : d ≤ n+3) (R : ℝ) : Continuous (soffset A h R) :=
  quotient_circle.continuous.comp (continuous_const.matrix_mulVec (cont_projS h R))

lemma soffset_phase (A : Mat d) (h : d ≤ 2*m+3) (R : ℝ) (k : Freq d)
    (hk : 0 < ‖freq A k‖) :
    (∫ y : Sph (2*m+3), mFourier k (soffset A h R y) ∂surface (2*m)) =
    (fball m (2*π*R*‖freq A k‖):ℂ) := by
  let v := pad h (freq A k)
  have hv : ‖‖freq A k‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),show ‖v‖ = ‖freq A k‖ from
      pad_norm h _,inv_mul_cancel₀ hk.ne']
  rw [← surface_phase hv]
  apply integral_congr_ae
  filter_upwards with y
  rw [soffset,character_physical,projS_inner,real_inner_smul_left]
  unfold v
  congr 1
  field_simp

end Inhomogeneous
end
