module
public import Levi
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem projective_peak {f : ℂ → ι → ℂ} {g : ℂ → κ → ℂ} {a : ℂ}
    {C : ℝ} (hf : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ g z)
    (hf0 : HasDerivAt f (a • f 0) 0)
    (he : energy (g 0) = C * energy (f 0))
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), energy (g z) ≤ C * energy (f z)) :
    HasDerivAt g (a • g 0) 0 := by
  let w : ℂ → ℂ := fun z => 1 - a*z
  have hw : ∀ z, HasDerivAt w (-a) z := by
    intro z
    simpa [w] using (((hasDerivAt_id' z).const_mul a).const_sub (1:ℂ))
  have hw0 : w 0 = 1 := by simp [w]
  have hF : HasDerivAt (w • f) 0 0 := by
    simpa [hw0] using (hw 0).smul hf0
  have hG := (hw 0).smul hg.self_of_nhds.hasDerivAt
  have h := energy_peak (f := w • f) (g := w • g) (C := C)
    (hf.mono fun z hz => (hw z).differentiableAt.smul hz)
    (hg.mono fun z hz => (hw z).differentiableAt.smul hz) hF hG
    (by simpa [hw0] using he) (by
      filter_upwards [hm] with z hz
      change energy (w z • g z) ≤ C * energy (w z • f z)
      simp only [energy_smul]
      rw [mul_left_comm C]
      exact mul_le_mul_of_nonneg_left hz (sq_nonneg _))
  rw [hw0,one_smul,neg_smul,← sub_eq_add_neg,sub_eq_zero] at h
  exact h ▸ hg.self_of_nhds.hasDerivAt

variable {n : ℕ}

theorem radial_vector (F : Vec n →L[ℂ] Vec n) {v : Vec n} (hv : v ≠ 0) :
    ∃ u : Vec n, u ≠ 0 ∧ ∃ a : ℂ, F u = a • v := by
  by_cases hi : Function.Injective F
  · obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective (f := F.toLinearMap) hi v
    refine ⟨u,fun h => hv ?_,1,by rwa [one_smul]⟩
    rw [← hu,h,map_zero]
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨u,w,he,hne⟩ := hi
    exact ⟨u-w,sub_ne_zero.mpr hne,0,by rw [map_sub,he,sub_self,zero_smul]⟩

/-- A regular chart at a point of the variety. Only the existence of
an immersion is used, no condition on the residual Jacobian. -/
def RegularAt (V : Set (Point n)) (p : Point n) :=
  ∃ φ : Vec n → Point n, φ 0 = p ∧ (∀ᶠ z in 𝓝 0, φ z ∈ V ∧ DifferentiableAt ℂ φ z) ∧
    Function.Injective (fderiv ℂ φ 0)

theorem radial_disc {V : Set (Point n)} {p : Point n} (hp : RegularAt V p)
    {D : Point n → Vec n} (hd : DifferentiableAt ℂ D p) (hne : D p ≠ 0) :
    ∃ (γ : ℂ → Point n) (v : Point n) (a : ℂ), γ 0 = p ∧ Disc γ ∧
      (∀ᶠ z in 𝓝 (0:ℂ), γ z ∈ V) ∧ HasDerivAt γ v 0 ∧ v ≠ 0 ∧
      HasDerivAt (D ∘ γ) (a • D p) 0 := by
  obtain ⟨φ,rfl,hφ,hi⟩ := hp
  let F := (fderiv ℂ D (φ 0)).comp (fderiv ℂ φ 0)
  obtain ⟨u,hu,a,ha⟩ := radial_vector F hne
  let l := fun z : ℂ => z • u
  have hl (z : ℂ) : HasDerivAt l u z := by
    simpa [l] using (hasDerivAt_id' z).smul_const u
  have hl0 : l 0 = 0 := zero_smul _ _
  have ht : Tendsto l (𝓝 0) (𝓝 0) := hl0 ▸ (hl 0).continuousAt.tendsto
  have hγ : HasDerivAt (φ ∘ l) (fderiv ℂ φ 0 u) 0 := by
    have hh : HasFDerivAt φ (fderiv ℂ φ 0) (l 0) := by
      rw [hl0]; exact hφ.self_of_nhds.2.hasFDerivAt
    exact hh.comp_hasDerivAt _ (hl 0)
  refine ⟨φ ∘ l,_,a,by rw [Function.comp_apply,hl0],
    (ht.eventually hφ).mono fun z hz => hz.2.comp z (hl z).differentiableAt,
    (ht.eventually hφ).mono fun _ hz => hz.1,hγ,fun he => hu (hi (he.trans (map_zero _).symm)),?_⟩
  have hD : HasFDerivAt D (fderiv ℂ D (φ 0)) ((φ ∘ l) 0) := by
    rw [Function.comp_apply,hl0]; exact hd.hasFDerivAt
  rw [← ha]
  exact hD.comp_hasDerivAt _ hγ
end EAC.ResultI
end
