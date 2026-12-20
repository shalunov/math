module

public import SKOriginalDrivenGraph

@[expose] public section


noncomputable section
open Set Filter Finset
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

def drivenMode (Ω g : J→ℝ) (q : SKFock.Index J) : SKFock.Fock J :=
  displacedSpin Ω g q.1 (lp.single 2 q.2 1)

def drivenEigenvalue (Ω g : J→ℝ) (q : SKFock.Index J) : ℝ :=
  (∑ j, Ω j*(q.2 j : ℝ))-physicalElastic Ω g

theorem drivenMode_orthonormal (Ω g : J→ℝ) : Orthonormal ℝ (drivenMode Ω g) := by
  rw [orthonormal_iff_ite]
  rintro ⟨s,q⟩ ⟨r,p⟩
  unfold drivenMode
  simp only [displacedSpin_inner]
  by_cases hsr : s=r
  · subst r
    rw [if_pos rfl,lp.inner_single_left,Real.inner_apply]
    by_cases hpq : p=q
    · subst p
      simp
    · have hn : q≠p := Ne.symm hpq
      simp [hn]
  · simp [hsr]

/-- Real Hilbert ℓ² equality is determined by the actual one-occupation
vectors, not by an assumed finite occupation truncation. -/
theorem finiteBath_map_eq_of_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : FiniteBathFock J →L[ℝ] F)
    (h : ∀q : J→ℕ, A (lp.single 2 q 1)=B (lp.single 2 q 1)) : A=B := by
  apply lp.ext_continuousLinearMap (by norm_num : (2:ℝ≥0∞)≠⊤)
  intro q
  apply ContinuousLinearMap.ext
  intro a
  change A (lp.single 2 q a)=B (lp.single 2 q a)
  have ha : lp.single (E:=fun _ : J→ℕ => ℝ) 2 q a = a • lp.single 2 q 1 := by
    rw [←lp.single_smul]
    simp
  rw [ha,map_smul,map_smul,h]

theorem drivenMode_orthogonal_eq_bot (Ω g : J→ℝ) :
    (Submodule.span ℝ (range (drivenMode Ω g)))ᗮ=⊥ := by
  let K : Submodule ℝ (SKFock.Fock J) := Submodule.span ℝ (range (drivenMode Ω g))
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  apply displacedSpin_coherent_total Ω g
  intro s z
  let W := (fockWeyl (physicalSpinShift Ω g s)).toContinuousLinearEquiv.toContinuousLinearMap
  let L := (innerSL ℝ v).comp ((originalSpinPlaceL s).comp W)
  have hL : L=0 := by
    apply finiteBath_map_eq_of_single
    intro q
    change ⟪v,drivenMode Ω g (s,q)⟫_ℝ=0
    exact (K.mem_orthogonal' v).mp hv _ (Submodule.subset_span ⟨(s,q),rfl⟩)
  have he := congrArg (fun l : FiniteBathFock J →L[ℝ] ℝ => l (finiteFockCoherent z)) hL
  exact he

/-- Actual normalized complete countable eigenframe of the original driven
diagonal operator, with literal spin sign and no oscillator truncation. -/
def originalDrivenBasis (Ω g : J→ℝ) : HilbertBasis (SKFock.Index J) ℝ (SKFock.Fock J) :=
  HilbertBasis.mkOfOrthogonalEqBot (drivenMode_orthonormal Ω g) (drivenMode_orthogonal_eq_bot Ω g)

theorem originalDrivenBasis_at (Ω g : J→ℝ) (q : SKFock.Index J) :
    originalDrivenBasis Ω g q=drivenMode Ω g q := by
  unfold originalDrivenBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

variable [DecidableEq J]

theorem originalDrivenBasis_eigen {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j) (g : J→ℝ) (q : SKFock.Index J) :
    ∃ x : (SKFock.coupled Ω hΩ 0 g).domain, (x:SKFock.Fock J)=originalDrivenBasis Ω g q ∧
      SKFock.coupled Ω hΩ 0 g x=drivenEigenvalue Ω g q • originalDrivenBasis Ω g q := by
  rw [originalDrivenBasis_at]
  exact original_driven_mode hΩ g q.1 q.2

omit [DecidableEq J] in
theorem drivenEigenvalue_lower {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ) (q : SKFock.Index J) :
    -physicalElastic Ω g ≤ drivenEigenvalue Ω g q := by
  have hn : 0≤∑ j, Ω j*(q.2 j : ℝ) := Finset.sum_nonneg fun j _ => mul_nonneg (hΩ j).le (by positivity)
  unfold drivenEigenvalue
  linarith

#print axioms originalDrivenBasis_eigen
end SK.PhysicalRenewal.Mehl
