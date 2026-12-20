module

public import SKOriginalDrivenEigenframe
public import SKSpectralDuhamel

@[expose] public section


noncomputable section
open Set Filter MeasureTheory Finset
open scoped InnerProductSpace

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*}

def originalPauliX : SKFock.Fock J →L[ℝ] SKFock.Fock J :=
  SKFock.spinXLinear.mkContinuous 1 (fun u => by
    change ‖SKFock.spinFlipVector u‖≤1*‖u‖
    rw [SKFock.spinFlipVector_norm,one_mul])

theorem originalPauliX_action (u : SKFock.Fock J) : originalPauliX u=SKFock.spinXLinear u := rfl

theorem originalPauliX_norm_le : ‖(originalPauliX : SKFock.Fock J →L[ℝ] SKFock.Fock J)‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [originalPauliX_action,one_mul]
  exact (SKFock.spinFlipVector_norm u).le

variable [Fintype J] [DecidableEq J]

def originalEnergyFloor (Ω : J→ℝ) (Γ : ℝ) (g : J→ℝ) : ℝ :=
  |Γ|+∑ j,2*g j^2/Ω j

omit [DecidableEq J] in
theorem originalEnergyFloor_nonneg {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ) :
    0≤originalEnergyFloor Ω Γ g := by
  unfold originalEnergyFloor
  apply add_nonneg (abs_nonneg _)
  exact Finset.sum_nonneg fun j _ => div_nonneg (by positivity) (hΩ j).le

theorem originalEigenvalue_floor {I : Type*} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i, ∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i) (i : I) :
    -originalEnergyFloor Ω Γ g ≤ ell i := by
  obtain ⟨x,hx,ha⟩ := hb i
  have h := SKFock.original_coercive Ω hΩ Γ g x
  have hF : 0≤⟪(x:SKFock.Fock J),SKFock.bathAction Ω x⟫_ℝ := by
    rw [SKFock.bath_form_exact Ω hΩ]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hΩ j).le (sq_nonneg _)
  rw [ha,hx,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,mul_one,mul_one] at h
  rw [hx] at hF
  unfold originalEnergyFloor
  linarith

private theorem original_flip_difference {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (x : SKFock.bathDomain Ω) :
    SKFock.coupled Ω hΩ Γ g x =
      SKFock.coupled Ω hΩ 0 g x + ((-Γ) • originalPauliX : SKFock.Fock J →L[ℝ] SKFock.Fock J) x := by
  change SKFock.bathAction Ω x + SKFock.perturbation Ω hΩ Γ g x =
    SKFock.bathAction Ω x + SKFock.perturbation Ω hΩ 0 g x + (-Γ) • SKFock.spinXLinear (x:SKFock.Fock J)
  simp only [SKFock.perturbation,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    Submodule.subtype_apply,neg_zero,zero_smul,zero_add]
  abel

/-- Exact first spin flip Duhamel step in the actual quantum oscillator
Hamiltonian and the true displaced diagonal energy frame. All operator,
domain, derivative and normalization dependencies are discharged. -/
theorem original_fock_transverse_duhamel {I : Type*} {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (Γ : ℝ) (g : J→ℝ) (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ)
    (hb : ∀ i, ∃ x : SKFock.bathDomain Ω, (x:SKFock.Fock J)=b i ∧
      SKFock.coupled Ω hΩ Γ g x=ell i • b i)
    {β : ℝ} (hβ : 0≤β) (x : SKFock.bathDomain Ω) :
    let V := spectralOrbit b ell (originalEigenvalue_floor hΩ Γ g b ell hb)
    let U := spectralOrbit (originalDrivenBasis Ω g) (drivenEigenvalue Ω g) (drivenEigenvalue_lower hΩ g)
    V β (x:SKFock.Fock J) = U β (x:SKFock.Fock J) + ∫ s in 0..β, U (β-s) (Γ • originalPauliX (V s x)) := by
  obtain ⟨S⟩ := SKFock.original_compact_resolvent Ω hΩ Γ g
  have hE : 0≤physicalElastic Ω g := by
    unfold physicalElastic
    exact Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hΩ j).le
  have h := spectral_perturbation_duhamel S (SKFock.coupled_symmetric Ω hΩ 0 g)
    (SKFock.coupled_symmetric Ω hΩ Γ g) (originalDrivenBasis Ω g) b (drivenEigenvalue Ω g) ell
    (originalDrivenBasis_eigen hΩ g) hb le_rfl ((-Γ) • originalPauliX)
    (original_flip_difference hΩ Γ g) hE (originalEnergyFloor_nonneg hΩ Γ g)
    (drivenEigenvalue_lower hΩ g) (originalEigenvalue_floor hΩ Γ g b ell hb) hβ x
  dsimp only
  rw [h]
  have hm (u : SKFock.Fock J) : ((-Γ) • originalPauliX : SKFock.Fock J→L[ℝ] SKFock.Fock J) u =
      -(Γ • originalPauliX u) := by
    change (-Γ) • originalPauliX u = _
    rw [neg_smul]
  simp_rw [hm,map_neg,intervalIntegral.integral_neg,sub_neg_eq_add]

#print axioms original_fock_transverse_duhamel
end SK.PhysicalRenewal.Mehl
