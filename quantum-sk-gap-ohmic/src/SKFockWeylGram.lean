module

public import SKFiniteDrivenFockMehler

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

def coherentDot (u v : J→ℝ) : ℝ := ∑ j, u j*v j

def weylAmp (θ z : J→ℝ) : ℝ := Real.exp (-coherentDot θ θ/2 - coherentDot θ z)

def weylCoherent (θ z : J→ℝ) : FiniteBathFock J :=
  weylAmp θ z • finiteFockCoherent (z+θ)

private theorem coherentDot_comm (u v : J→ℝ) : coherentDot u v = coherentDot v u := by
  unfold coherentDot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem coherentDot_add_l (u v w : J→ℝ) :
    coherentDot (u+v) w = coherentDot u w + coherentDot v w := by
  unfold coherentDot
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]

private theorem coherentDot_add_r (u v w : J→ℝ) :
    coherentDot u (v+w) = coherentDot u v + coherentDot u w := by
  unfold coherentDot
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem coherentDot_sub_r (u v w : J→ℝ) :
    coherentDot u (v-w) = coherentDot u v - coherentDot u w := by
  unfold coherentDot
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem weylCoherent_gram (θ z w : J→ℝ) :
    ⟪weylCoherent θ z,weylCoherent θ w⟫_ℝ = ⟪finiteFockCoherent z,finiteFockCoherent w⟫_ℝ := by
  unfold weylCoherent weylAmp
  rw [real_inner_smul_left,real_inner_smul_right,finiteFock_gram,finiteFock_gram]
  change _ = Real.exp (coherentDot z w)
  rw [show (∑ j,(z+θ) j*(w+θ) j)=coherentDot (z+θ) (w+θ) by rfl]
  rw [←Real.exp_add,←Real.exp_add,coherentDot_add_l,coherentDot_add_r,coherentDot_add_r,
    coherentDot_comm z θ]
  congr 1
  ring

theorem weylCoherent_dense (θ : J→ℝ) :
    Dense ((Submodule.span ℝ (range (weylCoherent θ))) : Set (FiniteBathFock J)) := by
  let K : Submodule ℝ (FiniteBathFock J) := Submodule.span ℝ (range (weylCoherent θ))
  let L : Submodule ℝ (FiniteBathFock J) := Submodule.span ℝ (range finiteFockCoherent)
  have hKL : K=L := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      exact L.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      have hm : weylCoherent θ (z-θ) ∈ K := Submodule.subset_span ⟨_,rfl⟩
      have hhm := K.smul_mem ((weylAmp θ (z-θ))⁻¹) hm
      have hpos : 0<weylAmp θ (z-θ) := Real.exp_pos _
      change finiteFockCoherent z ∈ K
      simpa only [weylCoherent,sub_add_cancel,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul] using hhm
  change Dense (↑K : Set (FiniteBathFock J))
  rw [hKL]
  exact finiteFock_dense

/-- Exact Weyl unitary on the original finite-mode occupation bath, derived
from its actual dense coherent Gram rather than postulated displacement. -/
def fockWeyl (θ : J→ℝ) : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathFock J :=
  Classical.choose (hilbert_isometry_of_gram finiteFockCoherent (weylCoherent θ)
    finiteFock_dense (weylCoherent_dense θ) (fun z w => (weylCoherent_gram θ z w).symm))

theorem fockWeyl_apply_coherent (θ z : J→ℝ) :
    fockWeyl θ (finiteFockCoherent z) = weylCoherent θ z :=
  Classical.choose_spec (hilbert_isometry_of_gram finiteFockCoherent (weylCoherent θ)
    finiteFock_dense (weylCoherent_dense θ) (fun z w => (weylCoherent_gram θ z w).symm)) z

theorem fockWeyl_symm_coherent (θ z : J→ℝ) :
    (fockWeyl θ).symm (finiteFockCoherent z) =
      Real.exp (-coherentDot θ θ/2+coherentDot θ z) • finiteFockCoherent (z-θ) := by
  apply (fockWeyl θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply,map_smul,fockWeyl_apply_coherent]
  unfold weylCoherent weylAmp
  rw [sub_add_cancel,smul_smul,←Real.exp_add,coherentDot_sub_r]
  have h : -coherentDot θ θ/2+coherentDot θ z+
      (-coherentDot θ θ/2-(coherentDot θ z-coherentDot θ θ)) = 0 := by ring
  rw [h,Real.exp_zero,one_smul]

/-- The exact displacement parameters for the finite physical linear force. -/
def forceDisplacement (Ω f : J→ℝ) (j : J) : ℝ :=
  oscillatorCoordinateScale (Ω j)*center (Ω j) (f j)

/-- Coherent formulas of the actual finite driven kernel and Weyl-conjugated
actual free kernel agree identically, keeping the true energy offset. -/
theorem finiteDriven_matches_weyl_coherent {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z) = finiteSpatialLp hΩ z) (f z : J→ℝ) :
    U.symm (finiteDrivenHeatOp hΩ ht f (U (finiteFockCoherent z))) =
      Real.exp (∑ j, t*(f j)^2/(2*(Ω j)^2)) •
        fockWeyl (forceDisplacement Ω f)
          (U.symm (finiteFreeHeatOp hΩ ht
            (U ((fockWeyl (forceDisplacement Ω f)).symm (finiteFockCoherent z))))) := by
  let θ := forceDisplacement Ω f
  rw [finiteMode_driven_coherent hΩ ht U hU, fockWeyl_symm_coherent, map_smul, hU,
    map_smul,finiteFreeHeatOp_coherent,←hU]
  simp only [map_smul,LinearIsometryEquiv.symm_apply_apply]
  rw [fockWeyl_apply_coherent]
  unfold weylCoherent weylAmp
  simp only [smul_smul,←Real.exp_add]
  have hz : dampedZ Ω t (z-θ)+θ = drivenZ Ω f t z := rfl
  change _ = _ • finiteFockCoherent (dampedZ Ω t (z-θ)+θ)
  rw [hz]
  congr 2
  have he (j : J) : drivenExp Ω f t z j =
      t*(f j)^2/(2*(Ω j)^2) - t*(Ω j/2) +
        θ j*(1-Real.exp (-(Ω j*t)))*(z j-θ j) := by
    let w := Ω j
    let a := oscillatorCoordinateScale w
    let d := center w (f j)
    have hw := hΩ j
    have ha : 0<a := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a^2 = w/2 := Real.sq_sqrt (by positivity)
    change t*(f j)^2/(2*w^2) - w*t/2 + w*d*(1-Real.exp (-(w*t)))*(z j/a-d)/2 =
      t*(f j)^2/(2*w^2) - t*(w/2) + (a*d)*(1-Real.exp (-(w*t)))*(z j-a*d)
    have hprod : a*(z j/a-d) = z j-a*d := by
      rw [mul_sub,mul_div_cancel₀ _ ha.ne']
    calc
      _ = t*(f j)^2/(2*w^2) - t*(w/2) +
          (w/2)*d*(1-Real.exp (-(w*t)))*(z j/a-d) := by ring
      _ = t*(f j)^2/(2*w^2) - t*(w/2) +
          (a*d)*(1-Real.exp (-(w*t)))*(a*(z j/a-d)) := by
            congr 1
            rw [←ha2]
            ring
      _ = _ := by rw [hprod]
  simp_rw [he]
  unfold coherentDot dampedZ
  simp only [Pi.sub_apply]
  simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [←Finset.mul_sum]
  have htgt : (∑ j, θ j*(1-Real.exp (-(Ω j*t)))*(z j-θ j)) =
      (∑ j, θ j*z j) - (∑ j, θ j*θ j) -
        ∑ j, θ j*(Real.exp (-(Ω j*t))*(z j-θ j)) := by
    rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [htgt]
  ring

/-- Exact physical driven kernel on all finite-mode occupation vectors, not
only coherent vectors. The scalar retains the original elastic shift. -/
theorem finiteDriven_matches_weyl {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z) = finiteSpatialLp hΩ z)
    (f : J→ℝ) (u : FiniteBathFock J) :
    U.symm (finiteDrivenHeatOp hΩ ht f (U u)) =
      Real.exp (∑ j, t*(f j)^2/(2*(Ω j)^2)) •
        fockWeyl (forceDisplacement Ω f)
          (U.symm (finiteFreeHeatOp hΩ ht (U ((fockWeyl (forceDisplacement Ω f)).symm u)))) := by
  let V := fockWeyl (forceDisplacement Ω f)
  let E := U.toContinuousLinearEquiv.toContinuousLinearMap
  let F := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D := F.comp ((finiteDrivenHeatOp hΩ ht f).comp E)
  let W := Real.exp (∑ j, t*(f j)^2/(2*(Ω j)^2)) •
    (V.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (F.comp ((finiteFreeHeatOp hΩ ht).comp
        (E.comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap))))
  let K : Submodule ℝ (FiniteBathFock J) := Submodule.span ℝ (range finiteFockCoherent)
  have hK : K ≤ LinearMap.ker (D-W).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    change D (finiteFockCoherent z) - W (finiteFockCoherent z)=0
    rw [sub_eq_zero]
    exact finiteDriven_matches_weyl_coherent hΩ ht U hU f z
  have hd := (finiteFock_dense (J:=J)).closure_eq
  have hcl := closure_minimal (show (K : Set (FiniteBathFock J)) ⊆ {v | D v = W v} from
    fun v hv => by
      have hh := hK hv
      change D v - W v = 0 at hh
      exact sub_eq_zero.mp hh) (isClosed_eq D.continuous W.continuous)
  change closure (K : Set (FiniteBathFock J)) = univ at hd
  rw [hd] at hcl
  exact hcl (mem_univ u)

#print axioms fockWeyl_apply_coherent
#print axioms fockWeyl_symm_coherent
#print axioms finiteDriven_matches_weyl_coherent
#print axioms finiteDriven_matches_weyl

end SK.PhysicalRenewal.Mehl
