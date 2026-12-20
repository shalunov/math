module

public import SKR102TwoSlabSpectral
public import SKOriginalMarkedSpinPath
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section


noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace SK.PhysicalRenewal.Mehl

variable {I J L E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem r102_two_slab_common_reference_log {Z Z₀ Z₁ Zref θ : ℝ}
    (hZ : 0<Z) (h₀ : 0<Z₀) (h₁ : 0<Z₁)
    (bound : Z≤Z₀^θ*Z₁^(1-θ)) :
    Real.log Z-Real.log Zref≤
      θ*(Real.log Z₀-Real.log Zref)+(1-θ)*(Real.log Z₁-Real.log Zref) := by
  have h := Real.strictMonoOn_log.monotoneOn hZ (by positivity : 0<Z₀^θ*Z₁^(1-θ)) bound
  rw [Real.log_mul (Real.rpow_pos_of_pos h₀ _).ne' (Real.rpow_pos_of_pos h₁ _).ne',
    Real.log_rpow h₀,Real.log_rpow h₁] at h
  linarith only [h]

variable [CompleteSpace E]

/-- On the literal reference basis (in particular the original spin /
oscillator occupation basis), the sharp product estimate uses exactly
the static whole-circle partitions, not their two separate slab
partitions. Unrelated Hamiltonians on the same Hilbert space are allowed.
Gibbs trace-class at each of the two doubled positive slab times
supplies the inherited trace cyclicity. -/
theorem r102_actual_two_slab_trace_basis_holder
    (c : HilbertBasis L ℝ E) (a : HilbertBasis I ℝ E) (b : HilbertBasis J ℝ E)
    (e : I→ℝ) (f : J→ℝ) {C₁ C₂ β s : ℝ} (h₁ : ∀ i,-C₁≤e i) (h₂ : ∀ j,-C₂≤f j)
    (hβ : 0<β) (hs : s∈Set.Icc (0:ℝ) β)
    (eSum : Summable (r102SlabEigenWeight e β)) (fSum : Summable (r102SlabEigenWeight f β))
    (ePos : 0<∑' i,r102SlabEigenWeight e β i) (fPos : 0<∑' j,r102SlabEigenWeight f β j)
    (es : Summable (r102SlabEigenWeight e (s+s)))
    (fs : Summable (r102SlabEigenWeight f ((β-s)+(β-s)))) :
    let A := realSpectralHeat a e h₁ hs.1
    let B := realSpectralHeat b f h₂ (sub_nonneg.mpr hs.2)
    (∑' i,⟪c i,A (B (c i))⟫_ℝ) ≤ (∑' i,r102SlabEigenWeight e β i)^(s/β)*
      (∑' j,r102SlabEigenWeight f β j)^(1-s/β) := by
  let A := realSpectralHeat a e h₁ hs.1
  let B := realSpectralHeat b f h₂ (sub_nonneg.mpr hs.2)
  have ha : hsMass a A≠⊤ := by
    unfold A
    rw [realSpectralHeat_basis_mass,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _=>(Real.exp_pos _).le) es]
    exact ENNReal.ofReal_ne_top
  have hb : hsMass a B≠⊤ := by
    unfold B
    rw [realSpectralHeat_basis_mass,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _=>(Real.exp_pos _).le) fs]
    exact ENNReal.ofReal_ne_top
  change (∑' i,⟪c i,A (B (c i))⟫_ℝ)≤_
  rw [←actual_hs_product_trace_basis_irrel a c A B ha hb]
  exact (r102_actual_ordered_two_slab_trace_holder a b e f h₁ h₂ hβ hs eSum fSum ePos fPos).2.2

section Aux
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- At fixed original disorder, the auxiliary instantaneous Gaussian
may be averaged *inside* the partition after applying the ordered heat
bound to each sample. This scalar Hölder form also covers general
auxiliary measures and never compares quenched variances. -/
theorem r102_auxiliary_annealed_two_slab_holder
    {Z₀ Z₁ M : Ω→ℝ} (hi₀ : Integrable Z₀ ν) (hi₁ : Integrable Z₁ ν)
    (hM : AEStronglyMeasurable M ν)
    (hp₀ : 0≤ᵐ[ν] Z₀) (hp₁ : 0≤ᵐ[ν] Z₁)
    (M0 : 0≤ᵐ[ν] M)
    (hA : 0<∫ x,Z₀ x ∂ν) (hB : 0<∫ x,Z₁ x ∂ν)
    {θ : ℝ} (hθ : θ∈Set.Icc (0:ℝ) 1)
    (hb : ∀ᵐ x ∂ν,M x≤(Z₀ x)^θ*(Z₁ x)^(1-θ)) :
    Integrable M ν ∧ (∫ x,M x ∂ν)≤(∫ x,Z₀ x ∂ν)^θ*(∫ x,Z₁ x ∂ν)^(1-θ) := by
  let A := ∫ x,Z₀ x ∂ν
  let B := ∫ x,Z₁ x ∂ν
  let G := A^θ*B^(1-θ)
  let f := fun x=>Z₀ x/A
  let g := fun x=>Z₁ x/B
  let W := fun x=>G*(θ*f x+(1-θ)*g x)
  have hG : 0≤G := mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _)
  have hiF : Integrable f ν := hi₀.div_const A
  have hiG : Integrable g ν := hi₁.div_const B
  have hiW : Integrable W ν :=
    ((hiF.const_mul θ).add (hiG.const_mul (1-θ))).const_mul G
  have cast : M≤ᵐ[ν] W := by
    filter_upwards [hb,hp₀,hp₁] with x hx hx0 hx1
    have ef : Z₀ x=A*f x := by unfold f; rw [mul_div_left_comm,div_self hA.ne',mul_one]
    have eg : Z₁ x=B*g x := by unfold g; rw [mul_div_left_comm,div_self hB.ne',mul_one]
    have nF : 0≤f x := div_nonneg hx0 hA.le
    have nG : 0≤g x := div_nonneg hx1 hB.le
    have C : (Z₀ x)^θ*(Z₁ x)^(1-θ)=G*((f x)^θ*(g x)^(1-θ)) := by
      rw [ef,eg,Real.mul_rpow hA.le nF,Real.mul_rpow hB.le nG]
      unfold G
      ring
    rw [C] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left
      (Real.geom_mean_le_arith_mean2_weighted hθ.1 (sub_nonneg.mpr hθ.2) nF nG (by ring)) hG)
  have hI : Integrable M ν := Integrable.mono' hiW hM
    (by filter_upwards [M0,cast] with x h0 hx
        simpa only [Real.norm_eq_abs,abs_of_nonneg h0] using hx)
  refine ⟨hI,(integral_mono_ae hI hiW cast).trans_eq ?_⟩
  unfold W
  rw [integral_const_mul,integral_add (hiF.const_mul θ) (hiG.const_mul (1-θ)),
    integral_const_mul,integral_const_mul]
  have hf : (∫ x,f x ∂ν)=1 := by
    unfold f; simp_rw [div_eq_mul_inv]; rw [integral_mul_const, ←div_eq_mul_inv,div_self hA.ne']
  have hg : (∫ x,g x ∂ν)=1 := by
    unfold g; simp_rw [div_eq_mul_inv]; rw [integral_mul_const, ←div_eq_mul_inv,div_self hB.ne']
  rw [hf,hg,mul_one,mul_one,show θ+(1-θ)=1 by ring,mul_one]

end Aux
end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_two_slab_common_reference_log
#print axioms SK.PhysicalRenewal.Mehl.r102_actual_two_slab_trace_basis_holder
#print axioms SK.PhysicalRenewal.Mehl.r102_auxiliary_annealed_two_slab_holder
