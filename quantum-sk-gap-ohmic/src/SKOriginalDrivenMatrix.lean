module

public import SKOriginalSpinWeyl
public import SKOriginalFockCoherentMatrix

@[expose] public section


noncomputable section
open Set Filter Finset
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

def displacedSpin (Ω g : J→ℝ) (s : Bool) (u : FiniteBathFock J) : SKFock.Fock J :=
  originalSpinPlaceL s (fockWeyl (physicalSpinShift Ω g s) u)

theorem displacedSpin_coherent (Ω g : J→ℝ) (s : Bool) (z : J→ℝ) :
    displacedSpin Ω g s (finiteFockCoherent z) =
      weylAmp (physicalSpinShift Ω g s) z • originalCoherentSection s (z+physicalSpinShift Ω g s) := by
  unfold displacedSpin
  rw [fockWeyl_apply_coherent]
  unfold weylCoherent
  rw [map_smul]
  rfl

theorem displacedSpin_inner (Ω g : J→ℝ) (s r : Bool) (u v : FiniteBathFock J) :
    ⟪displacedSpin Ω g s u,displacedSpin Ω g r v⟫_ℝ =
      if s=r then ⟪u,v⟫_ℝ else 0 := by
  unfold displacedSpin
  simp only [originalSpinPlaceL_apply,originalSpinPlace_inner]
  split
  · subst r
    exact (fockWeyl (physicalSpinShift Ω g s)).inner_map_map u v
  · rfl

theorem displacedSpin_coherent_total (Ω g : J→ℝ) (v : SKFock.Fock J)
    (h : ∀ s (z : J→ℝ), ⟪v,displacedSpin Ω g s (finiteFockCoherent z)⟫_ℝ=0) : v=0 := by
  apply originalCoherentSection_total
  intro s z
  let θ := physicalSpinShift Ω g s
  have ha : 0<weylAmp θ (z-θ) := Real.exp_pos _
  have hh := h s (z-θ)
  rw [displacedSpin_coherent,sub_add_cancel,real_inner_smul_right] at hh
  exact (mul_eq_zero.mp hh).resolve_left ha.ne'

private theorem shifted_number_scalar {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (s : Bool) (z w : J→ℝ) :
    (∑ j, Ω j*(z+physicalSpinShift Ω g s) j*(w+physicalSpinShift Ω g s) j) +
      physicalSpinSign s * (∑ j,g j*((z+physicalSpinShift Ω g s) j+(w+physicalSpinShift Ω g s) j)) =
      (∑ j, Ω j*z j*w j)-physicalElastic Ω g := by
  unfold physicalElastic
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let θ := physicalSpinShift Ω g s j
  have hF : physicalSpinSign s*g j= -(Ω j*θ) := by
    dsimp [θ]
    rw [physicalSpinShift_force hΩ]
    ring
  have hK : Ω j*θ^2=g j^2/Ω j := physicalSpinShift_elastic hΩ g s j
  change Ω j*(z j+θ)*(w j+θ)+physicalSpinSign s*(g j*((z j+θ)+(w j+θ))) =
    Ω j*z j*w j-g j^2/Ω j
  rw [←mul_assoc,hF,←hK]
  ring

variable [DecidableEq J]

/-- The displaced coherent vectors are in the literal original coupled
operator domain; no alternate oscillator Hamiltonian is substituted. -/
def displacedSpinDom {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (s : Bool) (z : J→ℝ) : SKFock.bathDomain Ω :=
  weylAmp (physicalSpinShift Ω g s) z • originalCoherentDom hΩ s (z+physicalSpinShift Ω g s)

omit [DecidableEq J] in
theorem displacedSpinDom_coe {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (s : Bool) (z : J→ℝ) : (displacedSpinDom hΩ g s z : SKFock.Fock J) =
      displacedSpin Ω g s (finiteFockCoherent z) := by
  rw [displacedSpin_coherent]
  rfl

/-- Exact diagonal Hamiltonian in the true displaced coherent family. The
scalar elastic shift is present and uses the original normal-ordering convention. -/
theorem original_displaced_number_matrix {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (s r : Bool) (z w : J→ℝ) :
    ⟪displacedSpin Ω g s (finiteFockCoherent z),
      SKFock.coupled Ω hΩ 0 g (displacedSpinDom hΩ g r w)⟫_ℝ =
      if s=r then ((∑ j,Ω j*z j*w j)-physicalElastic Ω g)*Real.exp (∑ j,z j*w j) else 0 := by
  let sz := physicalSpinShift Ω g s
  let rw' := physicalSpinShift Ω g r
  have hA : SKFock.coupled Ω hΩ 0 g (displacedSpinDom hΩ g r w) =
      weylAmp rw' w • SKFock.coupled Ω hΩ 0 g (originalCoherentDom hΩ r (w+rw')) := by
    change (SKFock.coupled Ω hΩ 0 g).toFun
      (weylAmp rw' w • originalCoherentDom hΩ r (w+rw')) = _
    exact map_smul _ _ _
  rw [displacedSpin_coherent,hA,real_inner_smul_left,real_inner_smul_right,original_diagonal_coherent_matrix]
  by_cases h : s=r
  · subst r
    simp only [if_true,one_mul]
    have hM := shifted_number_scalar hΩ g s z w
    change (∑ j,Ω j*(z+sz) j*(w+sz) j) +
      (if s then (-1:ℝ) else 1)*(∑ j,g j*((z+sz) j+(w+sz) j)) = _ at hM
    rw [hM]
    have hG := weylCoherent_gram sz z w
    unfold weylCoherent at hG
    rw [real_inner_smul_left,real_inner_smul_right,finiteFock_gram,finiteFock_gram] at hG
    change (weylAmp sz z * (weylAmp sz w * (((∑ j,Ω j*z j*w j)-physicalElastic Ω g) *
      Real.exp (∑ j,(z+sz) j*(w+sz) j)))) = _
    calc
      _ = ((∑ j, Ω j*z j*w j)-physicalElastic Ω g) *
          (weylAmp sz z * (weylAmp sz w * Real.exp (∑ j,(z+sz) j*(w+sz) j))) := by ring
      _ = _ := by rw [hG]
  · simp [h]

#print axioms displacedSpin_coherent_total
#print axioms original_displaced_number_matrix
end SK.PhysicalRenewal.Mehl
