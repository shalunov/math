module

public import SKOriginalCoherentSections
public import SKSpinDiagonalHeat
public import SKFockWeylGram

@[expose] public section


noncomputable section
open Set Filter Finset
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*}

def originalSpinPlaceLinear (s : Bool) : FiniteBathFock J →ₗ[ℝ] SKFock.Fock J where
  toFun := originalSpinPlace s
  map_add' u v := by
    apply lp.ext
    funext q
    simp only [originalSpinPlace_at,lp.coeFn_add,Pi.add_apply]
    split <;> simp_all
  map_smul' a u := by
    apply lp.ext
    funext q
    simp only [originalSpinPlace_at,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    split <;> simp_all

theorem originalSpinPlace_norm (s : Bool) (u : FiniteBathFock J) :
    ‖originalSpinPlace s u‖=‖u‖ := by
  have h := originalSpinPlace_inner s s u u
  rw [if_pos rfl,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact le_antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

def originalSpinPlaceL (s : Bool) : FiniteBathFock J →L[ℝ] SKFock.Fock J :=
  (originalSpinPlaceLinear s).mkContinuous 1 (fun u => by
    change ‖originalSpinPlace s u‖ ≤ 1*‖u‖
    rw [originalSpinPlace_norm,one_mul])

@[simp] theorem originalSpinPlaceL_apply (s : Bool) (u : FiniteBathFock J) :
    originalSpinPlaceL s u=originalSpinPlace s u := rfl

def physicalSpinShift (Ω g : J→ℝ) (s : Bool) : J→ℝ :=
  fun j => -physicalSpinSign s*g j/(Ω j)

theorem physicalSpinDisplacement {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (g : J→ℝ) (s : Bool) : forceDisplacement Ω (physicalSpinForce Ω g s)=physicalSpinShift Ω g s := by
  funext j
  let w := Ω j
  have hw : 0<w := hΩ j
  have hS : Real.sqrt (w/2)*Real.sqrt (2*w)=w := by
    rw [←Real.sqrt_mul (show 0≤w/2 by positivity),show w/2*(2*w)=w^2 by ring,Real.sqrt_sq hw.le]
  change Real.sqrt (w/2)*(-physicalSpinSign s*g j*Real.sqrt (2*w)/w^2) =
    -physicalSpinSign s*g j/w
  calc
    _ = (-physicalSpinSign s*g j)*(Real.sqrt (w/2)*Real.sqrt (2*w))/w^2 := by ring
    _ = _ := by rw [hS]; field_simp [hw.ne']

def physicalElastic [Fintype J] (Ω g : J→ℝ) : ℝ := ∑ j,g j^2/Ω j

theorem physicalSpinShift_force {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) (s : Bool) (j : J) :
    Ω j * physicalSpinShift Ω g s j = -physicalSpinSign s*g j := by
  unfold physicalSpinShift
  exact mul_div_cancel₀ _ (hΩ j).ne'

theorem physicalSpinShift_elastic {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) (s : Bool) (j : J) :
    Ω j * (physicalSpinShift Ω g s j)^2 = (g j)^2 / Ω j := by
  have hsign : (-physicalSpinSign s)^2=1 := by cases s <;> norm_num [physicalSpinSign]
  unfold physicalSpinShift
  rw [div_pow,mul_pow,hsign,one_mul]
  field_simp [(hΩ j).ne']

theorem physicalSpinForce_shift_energy {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (g : J→ℝ) (s : Bool) (j : J) :
    (physicalSpinForce Ω g s j)^2/(2*(Ω j)^2) = (g j)^2/Ω j := by
  have hsign : (-physicalSpinSign s)^2=1 := by cases s <;> norm_num [physicalSpinSign]
  unfold physicalSpinForce
  rw [mul_pow,mul_pow,hsign,one_mul,Real.sq_sqrt (by have := hΩ j; positivity)]
  field_simp [(hΩ j).ne']

#print axioms originalSpinPlaceL_apply
#print axioms physicalSpinDisplacement
#print axioms physicalSpinShift_elastic

end SK.PhysicalRenewal.Mehl
