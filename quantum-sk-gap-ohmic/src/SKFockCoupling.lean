module

public import SKFockDomain

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*}

def flipEquiv : Index L ≃ Index L where
  toFun q := (!q.1, q.2)
  invFun q := (!q.1, q.2)
  left_inv q := by cases q.1 <;> simp
  right_inv q := by cases q.1 <;> simp

@[simp] theorem flip_flip (q : Index L) : flipEquiv (flipEquiv q) = q :=
  flipEquiv.left_inv q

noncomputable def spinFlipVector (u : Fock L) : Fock L :=
  ⟨fun q => u (flipEquiv q), (square_summable_iff _).mp
    ((square_summable u).comp_injective flipEquiv.injective)⟩

theorem spinFlipVector_norm (u : Fock L) : ‖spinFlipVector u‖ = ‖u‖ := by
  have h : ‖spinFlipVector u‖^2 = ‖u‖^2 := by
    rw [norm_sq_occupation, norm_sq_occupation]
    exact flipEquiv.tsum_eq (fun q => (u q)^2)
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

noncomputable def spinXLinear : Fock L →ₗ[ℝ] Fock L where
  toFun := spinFlipVector
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)

def spinSign (q : Index L) : ℝ := if q.1 then -1 else 1

theorem spinSign_abs (q : Index L) : |spinSign q| = 1 := by
  unfold spinSign
  split <;> norm_num

noncomputable def spinZ : Fock L →L[ℝ] Fock L :=
  diagonal spinSign 1 zero_le_one (fun q => (spinSign_abs q).le)

@[simp] theorem spinZ_at (u : Fock L) (q : Index L) : spinZ u q = spinSign q * u q :=
  diagonal_at _ _ _ _ _ _

@[simp] theorem spinX_at (u : Fock L) (q : Index L) : spinXLinear u q = u (flipEquiv q) :=
  rfl

theorem spinX_symmetric : (spinXLinear (L := L)).IsSymmetric := by
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← flipEquiv.tsum_eq (fun q => inner ℝ (spinXLinear u q) (v q))]
  simp only [spinX_at, flip_flip]

variable [Fintype L] [DecidableEq L]

noncomputable def createOn (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L) :
    bathDomain Ω →ₗ[ℝ] Fock L where
  toFun u := creator j u.1 (bathDomain_to_modeDomain Ω hΩ j u)
  map_add' u v := lp.ext (funext fun q => by
    change raise j (fun p => u.1 p + v.1 p) q = raise j u.1 q + raise j v.1 q
    by_cases hq : 0 < q.2 j <;> simp [raise, hq, mul_add])
  map_smul' r u := lp.ext (funext fun q => by
    change raise j (fun p => r * u.1 p) q = r * raise j u.1 q
    by_cases hq : 0 < q.2 j <;> simp [raise, hq, mul_left_comm])

noncomputable def destroyOn (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L) :
    bathDomain Ω →ₗ[ℝ] Fock L where
  toFun u := annihilator j u.1 (bathDomain_to_modeDomain Ω hΩ j u)
  map_add' u v := lp.ext (funext fun q => by
    change lower j (fun p => u.1 p + v.1 p) q = lower j u.1 q + lower j v.1 q
    simp [lower, mul_add])
  map_smul' r u := lp.ext (funext fun q => by
    change lower j (fun p => r * u.1 p) q = r * lower j u.1 q
    simp [lower, mul_left_comm])

@[simp] theorem createOn_at (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L)
    (u : bathDomain Ω) (q : Index L) : createOn Ω hΩ j u q = raise j u.1 q := rfl

@[simp] theorem destroyOn_at (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L)
    (u : bathDomain Ω) (q : Index L) : destroyOn Ω hΩ j u q = lower j u.1 q := rfl

theorem spinZ_created_destroyed_adjoint (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L)
    (u v : bathDomain Ω) :
    inner ℝ (spinZ (createOn Ω hΩ j u)) (v : Fock L) =
      inner ℝ (u : Fock L) (spinZ (destroyOn Ω hΩ j v)) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  rw [← successor_tsum j _ (fun q hq => by simp [raise, hq])]
  apply tsum_congr
  intro q
  simp only [spinZ_at, createOn_at, destroyOn_at, Real.inner_apply, raise_at_up, lower]
  have hsign : spinSign (up j q) = spinSign q := rfl
  rw [hsign]
  ring

noncomputable def perturbation (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ) :
    bathDomain Ω →ₗ[ℝ] Fock L :=
  (-Γ) • (spinXLinear.comp (bathDomain Ω).subtype) +
    ∑ j, g j • spinZ.toLinearMap.comp (createOn Ω hΩ j + destroyOn Ω hΩ j)

/-- Original finite-mode oscillator Hamiltonian H_b−ΓX+Z∑g_j(b_j+b_j†). -/
noncomputable def coupled (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ) :
    Fock L →ₗ.[ℝ] Fock L :=
  ⟨bathDomain Ω, bathAction Ω + perturbation Ω hΩ Γ g⟩

@[simp] theorem coupled_domain (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ) :
    (coupled Ω hΩ Γ g).domain = bathDomain Ω := rfl

theorem perturbation_symmetric (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (u v : bathDomain Ω) :
    inner ℝ (perturbation Ω hΩ Γ g u) (v : Fock L) =
      inner ℝ (u : Fock L) (perturbation Ω hΩ Γ g v) := by
  simp only [perturbation, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.sum_apply, ContinuousLinearMap.coe_coe, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    sum_inner, inner_sum, map_add]
  rw [spinX_symmetric]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have h1 := spinZ_created_destroyed_adjoint Ω hΩ j u v
  have h2 := spinZ_created_destroyed_adjoint Ω hΩ j v u
  have hh : inner ℝ (spinZ (destroyOn Ω hΩ j u)) (v : Fock L) =
      inner ℝ (u : Fock L) (spinZ (createOn Ω hΩ j v)) :=
    (real_inner_comm _ _).trans (h2.symm.trans (real_inner_comm _ _))
  rw [hh, h1, add_comm]

theorem coupled_symmetric (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ) :
    (coupled Ω hΩ Γ g).IsFormalAdjoint (coupled Ω hΩ Γ g) := by
  change ∀ u v : bathDomain Ω,
    inner ℝ (bathAction Ω u + perturbation Ω hΩ Γ g u) (v : Fock L) =
    inner ℝ (u : Fock L) (bathAction Ω v + perturbation Ω hΩ Γ g v)
  intro u v
  rw [inner_add_left, inner_add_right, perturbation_symmetric]
  exact congrArg (fun x => x + _) (bath_symmetric Ω u v)

end SKFock

#print axioms SKFock.spinX_symmetric
#print axioms SKFock.spinZ_created_destroyed_adjoint
#print axioms SKFock.coupled_domain
#print axioms SKFock.coupled_symmetric
