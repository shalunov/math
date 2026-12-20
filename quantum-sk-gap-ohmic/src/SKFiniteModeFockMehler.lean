module

public import SKMehlerFiniteMode
public import SKFiniteSpatialCoherent
public import SKFockFiniteCoherent
public import SKPhysicalL2Kernel

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

abbrev FiniteBathSpatial (J : Type*) [Fintype J] := Lp ℝ 2 (volume : Measure (J→ℝ))

def finiteSpatialLp {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (z : J→ℝ) : FiniteBathSpatial J :=
  (finiteSpatial_memLp hΩ z).toLp _

theorem finiteSpatialLp_ae {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (z : J→ℝ) :
    finiteSpatialLp hΩ z =ᵐ[volume] finiteSpatialTest Ω z := (finiteSpatial_memLp hΩ z).coeFn_toLp

theorem finiteSpatialLp_gram {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (z w : J→ℝ) :
    ⟪finiteSpatialLp hΩ z,finiteSpatialLp hΩ w⟫_ℝ = Real.exp (∑ j,z j*w j) := by
  rw [L2.inner_def,←finiteSpatial_gram hΩ]
  apply integral_congr_ae
  filter_upwards [finiteSpatialLp_ae hΩ z,finiteSpatialLp_ae hΩ w] with x hz hw
  rw [Real.inner_apply,hz,hw,mul_comm]

theorem finiteSpatialLp_dense {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) :
    Dense ((Submodule.span ℝ (range (finiteSpatialLp hΩ))) : Set (FiniteBathSpatial J)) := by
  let K : Submodule ℝ (FiniteBathSpatial J) := Submodule.span ℝ (range (finiteSpatialLp hΩ))
  have hK : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    have ho (z : J→ℝ) : (∫ x, u x * finiteSpatialTest Ω z x) = 0 := by
      have hz := (K.mem_orthogonal u).mp hu (finiteSpatialLp hΩ z) (Submodule.subset_span ⟨z,rfl⟩)
      calc
        _ = ⟪finiteSpatialLp hΩ z,u⟫_ℝ := by
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [finiteSpatialLp_ae hΩ z] with x hx
          rw [Real.inner_apply,hx,mul_comm]
        _ = 0 := hz
    rw [Submodule.mem_bot]
    exact Lp.ext ((finiteSpatial_total hΩ (Lp.memLp u) ho).trans
      (Lp.coeFn_zero ℝ 2 (volume : Measure (J→ℝ))).symm)
  rw [dense_iff_closure_eq]
  change (K.topologicalClosure : Set (FiniteBathSpatial J)) = univ
  rw [←K.orthogonal_orthogonal_eq_closure,hK,Submodule.bot_orthogonal_eq_top,Submodule.top_coe]

theorem finiteFock_dense : Dense ((Submodule.span ℝ (range (finiteFockCoherent (J:=J)))) :
    Set (FiniteBathFock J)) := by
  let K : Submodule ℝ (FiniteBathFock J) := Submodule.span ℝ (range finiteFockCoherent)
  have hK : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    rw [Submodule.mem_bot]
    exact finiteFock_total u (fun z => (K.mem_orthogonal' u).mp hu _
      (Submodule.subset_span ⟨z,rfl⟩))
  rw [dense_iff_closure_eq]
  change (K.topologicalClosure : Set (FiniteBathFock J)) = univ
  rw [←K.orthogonal_orthogonal_eq_closure,hK,Submodule.bot_orthogonal_eq_top,Submodule.top_coe]

/-- Actual finite-mode occupation counting space and physical Cartesian
Lebesgue bath are unitarily identified on all real coherent probes. -/
theorem finiteMode_spatial_unitary {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) :
    ∃ U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J,
      ∀ z, U (finiteFockCoherent z) = finiteSpatialLp hΩ z :=
  hilbert_isometry_of_gram finiteFockCoherent (finiteSpatialLp hΩ)
    finiteFock_dense (finiteSpatialLp_dense hΩ) (fun z w => by
      rw [finiteFock_gram,finiteSpatialLp_gram])

def finiteFreeL2Kernel {Ω : J→ℝ} {t : ℝ} (hΩ : ∀ j,0<Ω j) (ht : 0<t) :
    PhysicalL2Kernel (volume : Measure (J→ℝ)) where
  K := finiteKernel Ω t
  row := finiteKernel_row_memLp hΩ ht
  jointly := (finiteKernel_pair_continuous Ω t).aestronglyMeasurable
  diag := by
    simp_rw [finiteKernel_row_sq hΩ ht]
    exact finiteKernel_diag_integrable hΩ (add_pos ht ht)

def finiteFreeHeatOp {Ω : J→ℝ} {t : ℝ} (hΩ : ∀ j,0<Ω j) (ht : 0<t) :
    FiniteBathSpatial J →L[ℝ] FiniteBathSpatial J := (finiteFreeL2Kernel hΩ ht).operator

def freeWeight (Ω : J→ℝ) (q : J→ℕ) : ℝ :=
  ∑ j, Ω j * ((q j : ℝ) + 1/2)

def dampedZ (Ω : J→ℝ) (t : ℝ) (z : J→ℝ) (j : J) : ℝ := Real.exp (-(Ω j*t))*z j

private theorem scalarPhysical_coherent {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x z : ℝ) :
    (∫ y, kernel Ω t x y * singleSpatialTest Ω z y) =
      Real.exp (-(Ω*t)/2) * singleSpatialTest Ω (Real.exp (-(Ω*t))*z) x := by
  unfold singleSpatialTest
  simp_rw [mul_left_comm (kernel Ω t x _) (spatialCoherentScale Ω) _,integral_const_mul]
  rw [kernel_coherentTest hΩ ht,←mul_div_assoc]
  ring

theorem finiteFree_kernel_coherent {Ω : J→ℝ} {t : ℝ} (hΩ : ∀ j,0<Ω j) (ht : 0<t)
    (x z : J→ℝ) :
    (∫ y, finiteKernel Ω t x y * finiteSpatialTest Ω z y) =
      Real.exp (-t*(∑ j, Ω j/2)) * finiteSpatialTest Ω (dampedZ Ω t z) x := by
  unfold finiteKernel finiteSpatialTest
  simp_rw [←Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (j : J) (y : ℝ) => kernel (Ω j) t (x j) y * singleSpatialTest (Ω j) (z j) y)]
  simp_rw [scalarPhysical_coherent (hΩ _) ht,Finset.prod_mul_distrib, ←Real.exp_sum]
  have he : (∑ j, -(Ω j*t)/2) = -t*(∑ j,Ω j/2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [he]
  rfl

theorem finiteFreeHeatOp_coherent {Ω : J→ℝ} {t : ℝ} (hΩ : ∀ j,0<Ω j) (ht : 0<t)
    (z : J→ℝ) :
    finiteFreeHeatOp hΩ ht (finiteSpatialLp hΩ z) =
      Real.exp (-t*(∑ j,Ω j/2)) • finiteSpatialLp hΩ (dampedZ Ω t z) := by
  let c := Real.exp (-t*(∑ j,Ω j/2))
  let z' := dampedZ Ω t z
  have h₁ := (finiteFreeL2Kernel hΩ ht).operator_ae (finiteSpatialLp hΩ z)
  have h₂ := (Lp.coeFn_smul c (finiteSpatialLp hΩ z')).trans
    ((finiteSpatialLp_ae hΩ z').const_smul c)
  have h₃ (x : J→ℝ) :
      (∫ y, finiteKernel Ω t x y * finiteSpatialLp hΩ z y) =
        ∫ y, finiteKernel Ω t x y * finiteSpatialTest Ω z y := by
    apply integral_congr_ae
    filter_upwards [finiteSpatialLp_ae hΩ z] with y hy
    rw [hy]
  apply Lp.ext
  filter_upwards [h₁,h₂] with x h₁x h₂x
  change (finiteFreeL2Kernel hΩ ht).operator (finiteSpatialLp hΩ z) x =
    (c • finiteSpatialLp hΩ z' : FiniteBathSpatial J) x
  rw [h₁x,h₂x]
  change (∫ y, finiteKernel Ω t x y * finiteSpatialLp hΩ z y) = _
  rw [h₃]
  exact finiteFree_kernel_coherent hΩ ht x z

private theorem finiteFock_damped (Ω z : J→ℝ) (q : J→ℕ) (t : ℝ) :
    Real.exp (-t*(∑ j,Ω j/2))*finiteFockAmplitude (dampedZ Ω t z) q =
      Real.exp (-t*freeWeight Ω q)*finiteFockAmplitude z q := by
  have hc (j : J) :
      fockAmplitude (dampedZ Ω t z j) (q j) =
        Real.exp (-(Ω j*t)*(q j : ℝ)) * fockAmplitude (z j) (q j) := by
    unfold dampedZ fockAmplitude
    rw [mul_pow,←Real.exp_nat_mul,←mul_div_assoc]
    congr 2
    ring
  unfold finiteFockAmplitude
  simp_rw [hc,Finset.prod_mul_distrib,←Real.exp_sum]
  rw [←mul_assoc,←Real.exp_add]
  congr 2
  unfold freeWeight
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The actual finite-mode physical heat transport on the complete
occupation bath, with all physical zero-point energies explicit. -/
theorem finiteMode_heat_exact {Ω : J→ℝ} {t : ℝ} (hΩ : ∀ j,0<Ω j) (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z) = finiteSpatialLp hΩ z)
    (u : FiniteBathFock J) (q : J→ℕ) :
    U.symm (finiteFreeHeatOp hΩ ht (U u)) q = Real.exp (-t*freeWeight Ω q) * u q := by
  let eval : FiniteBathFock J →L[ℝ] ℝ :=
    let h : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
    lp.evalCLM ℝ (fun _ : J→ℕ => ℝ) 2 q
  let A : FiniteBathFock J →L[ℝ] ℝ :=
    eval.comp (U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((finiteFreeHeatOp hΩ ht).comp U.toContinuousLinearEquiv.toContinuousLinearMap))
  let c := Real.exp (-t*freeWeight Ω q)
  let B : FiniteBathFock J →L[ℝ] ℝ := c • eval
  have hAB (z : J→ℝ) : A (finiteFockCoherent z) = B (finiteFockCoherent z) := by
    change U.symm (finiteFreeHeatOp hΩ ht (U (finiteFockCoherent z))) q =
      c * finiteFockCoherent z q
    rw [hU,finiteFreeHeatOp_coherent,map_smul,←hU,U.symm_apply_apply]
    exact finiteFock_damped Ω z q t
  let K : Submodule ℝ (FiniteBathFock J) := Submodule.span ℝ (range finiteFockCoherent)
  have hK : K ≤ LinearMap.ker (A-B).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    change (A-B) (finiteFockCoherent z) = 0
    rw [sub_apply,sub_eq_zero]
    exact hAB z
  have hd := (finiteFock_dense (J:=J)).closure_eq
  have hcl := closure_minimal
    (show (K : Set (FiniteBathFock J)) ⊆ {v | A v = B v} from fun v hv => by
      have hh := hK hv
      change (A-B) v = 0 at hh
      change A v = B v
      rwa [sub_apply,sub_eq_zero] at hh)
    (isClosed_eq A.continuous B.continuous)
  change closure (K : Set (FiniteBathFock J)) = univ at hd
  rw [hd] at hcl
  exact hcl (mem_univ u)

#print axioms finiteMode_spatial_unitary
#print axioms finiteFree_kernel_coherent
#print axioms finiteMode_heat_exact

end SK.PhysicalRenewal.Mehl
