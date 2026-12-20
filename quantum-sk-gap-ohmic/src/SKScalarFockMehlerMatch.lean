module

public import SKMehlerOperator
public import SKPhysicalGramIsometry
public import SKFockOneModeCoherent

@[expose] public section


noncomputable section
open Filter Set
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl

def spatialCoherentScale (Ω : ℝ) : ℝ := (Real.sqrt (Real.sqrt (Real.pi/Ω)))⁻¹
def oscillatorCoordinateScale (Ω : ℝ) : ℝ := Real.sqrt (Ω/2)

/-- Unit-normalized real physical coherent probes, in dimensionless Fock
coordinate z; the normalization is on the zero-parameter vector. -/
def normalizedSpatialCoherent (Ω : ℝ) (hΩ : 0 < Ω) (z : ℝ) : PhysicalL2 :=
  spatialCoherentScale Ω • coherentLp Ω hΩ (z/oscillatorCoordinateScale Ω)

private theorem physicalScale_pos {Ω : ℝ} (hΩ : 0 < Ω) : 0 < spatialCoherentScale Ω := by
  unfold spatialCoherentScale
  positivity

private theorem coordinateScale_pos {Ω : ℝ} (hΩ : 0 < Ω) : 0 < oscillatorCoordinateScale Ω := by
  unfold oscillatorCoordinateScale
  positivity

theorem normalizedSpatialCoherent_inner (Ω : ℝ) (hΩ : 0 < Ω) (z w : ℝ) :
    ⟪normalizedSpatialCoherent Ω hΩ z, normalizedSpatialCoherent Ω hΩ w⟫_ℝ =
      Real.exp (z*w) := by
  unfold normalizedSpatialCoherent
  rw [real_inner_smul_left,real_inner_smul_right,coherentLp_inner]
  have hd : oscillatorCoordinateScale Ω ^ 2 = Ω/2 :=
    Real.sq_sqrt (by positivity)
  have hq : Ω * (z/oscillatorCoordinateScale Ω) * (w/oscillatorCoordinateScale Ω)/2 = z*w := by
    calc
      _ = (Ω/2)/(oscillatorCoordinateScale Ω ^ 2)*(z*w) := by
        field_simp [(coordinateScale_pos hΩ).ne']
      _ = _ := by rw [hd,div_self (by positivity : Ω/2 ≠ 0),one_mul]
  rw [hq]
  have hn : spatialCoherentScale Ω * spatialCoherentScale Ω * Real.sqrt (Real.pi/Ω) = 1 := by
    have hp : 0 < Real.sqrt (Real.pi/Ω) := by positivity
    unfold spatialCoherentScale
    rw [← mul_inv_rev,← pow_two,Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  calc
    _ = Real.exp (z*w) * (spatialCoherentScale Ω * spatialCoherentScale Ω * Real.sqrt (Real.pi/Ω)) := by ring
    _ = _ := by rw [hn,mul_one]

theorem normalizedSpatialCoherent_dense (Ω : ℝ) (hΩ : 0 < Ω) :
    Dense ((Submodule.span ℝ (range (normalizedSpatialCoherent Ω hΩ))) : Set PhysicalL2) := by
  let R : Submodule ℝ PhysicalL2 := Submodule.span ℝ (range (normalizedSpatialCoherent Ω hΩ))
  let S : Submodule ℝ PhysicalL2 := Submodule.span ℝ (range (coherentLp Ω hΩ))
  change Dense (↑R : Set PhysicalL2)
  suffices h : R = S by rw [h]; exact coherentLp_dense Ω hΩ
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact S.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    have h : normalizedSpatialCoherent Ω hΩ (z*oscillatorCoordinateScale Ω) ∈ R :=
      Submodule.subset_span ⟨_,rfl⟩
    have h' := R.smul_mem (spatialCoherentScale Ω)⁻¹ h
    change coherentLp Ω hΩ z ∈ R
    simpa only [normalizedSpatialCoherent,mul_div_cancel_right₀ _ (coordinateScale_pos hΩ).ne',
      smul_smul,inv_mul_cancel₀ (physicalScale_pos hΩ).ne',one_smul] using h'

/-- The actual one-mode spatial oscillator representation is the normalized
occupation basis, with the declared correspondence on every coherent probe. -/
theorem oneMode_spatial_unitary (Ω : ℝ) (hΩ : 0 < Ω) :
    ∃ U : OneModeFock ≃ₗᵢ[ℝ] PhysicalL2,
      ∀ z, U (fockCoherent z) = normalizedSpatialCoherent Ω hΩ z :=
  hilbert_isometry_of_gram fockCoherent (normalizedSpatialCoherent Ω hΩ)
    fockCoherent_dense (normalizedSpatialCoherent_dense Ω hΩ) (fun z w => by
      rw [fockCoherent_inner,normalizedSpatialCoherent_inner])

private theorem normalizedSpatial_heat {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (z : ℝ) :
    scalarHeatOp hΩ ht (normalizedSpatialCoherent Ω hΩ z) =
      Real.exp (-(Ω*t)/2) • normalizedSpatialCoherent Ω hΩ (Real.exp (-(Ω*t))*z) := by
  simp only [normalizedSpatialCoherent,map_smul,scalarHeatOp_coherent,smul_smul,
    ←mul_div_assoc,mul_comm (spatialCoherentScale Ω)]

/-- For every actual pure one-mode occupation vector, the corresponding
original scalar continuum heat operator is entrywise the number heat
semigroup, including the physical zero-point shift Ω/2. -/
theorem oneMode_heat_exact {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t)
    (U : OneModeFock ≃ₗᵢ[ℝ] PhysicalL2)
    (hU : ∀ z, U (fockCoherent z) = normalizedSpatialCoherent Ω hΩ z)
    (u : OneModeFock) (n : ℕ) :
    U.symm (scalarHeatOp hΩ ht (U u)) n =
      Real.exp (-(Ω*t)*((n:ℝ)+1/2)) * u n := by
  let eval : OneModeFock →L[ℝ] ℝ :=
    let h : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
    lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n
  let A : OneModeFock →L[ℝ] ℝ :=
    eval.comp (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((scalarHeatOp hΩ ht).comp U.toContinuousLinearEquiv.toContinuousLinearMap))
  let c := Real.exp (-(Ω*t)*((n:ℝ)+1/2))
  let B : OneModeFock →L[ℝ] ℝ := c • eval
  have hAB (z : ℝ) : A (fockCoherent z) = B (fockCoherent z) := by
    change U.symm (scalarHeatOp hΩ ht (U (fockCoherent z))) n =
      c * fockCoherent z n
    rw [hU, normalizedSpatial_heat, map_smul, ←hU, U.symm_apply_apply]
    change Real.exp (-(Ω*t)/2) * fockAmplitude (Real.exp (-(Ω*t))*z) n =
      c * fockAmplitude z n
    unfold fockAmplitude c
    rw [mul_pow,←Real.exp_nat_mul,←mul_div_assoc,←mul_div_assoc,←mul_assoc,←Real.exp_add]
    congr 2
    ring
  let K : Submodule ℝ OneModeFock := Submodule.span ℝ (range fockCoherent)
  have hK : K ≤ LinearMap.ker (A-B).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    change (A-B) (fockCoherent z) = 0
    rw [sub_apply,sub_eq_zero]
    exact hAB z
  have hd := fockCoherent_dense.closure_eq
  have hcl := closure_minimal
    (show (K : Set OneModeFock) ⊆ {v | A v = B v} from fun v hv => by
      have hh := hK hv
      change (A-B) v = 0 at hh
      change A v = B v
      rwa [sub_apply,sub_eq_zero] at hh)
    (isClosed_eq A.continuous B.continuous)
  change closure (K : Set OneModeFock) = univ at hd
  rw [hd] at hcl
  exact hcl (mem_univ u)

#print axioms oneMode_spatial_unitary
#print axioms oneMode_heat_exact

end SK.PhysicalRenewal.Mehl
